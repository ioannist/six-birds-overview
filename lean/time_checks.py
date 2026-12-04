#!/usr/bin/env python3
"""Measure cold checks at committed HEAD and update the public catalogue."""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import signal
import subprocess
import sys
import tempfile
import time

from checks import CATALOGUE, ROOT, disk_size, load_catalogue, runtime, update_readme

REPO = ROOT.parent
SAMPLE_SECONDS = 30


def git(*args):
    return subprocess.check_output(['git', *args], cwd=REPO, text=True).strip()


def allocated_bytes(directory):
    # Files can vanish while du walks a live build (e.g. *.part downloads); du then exits 1
    # but still prints the total, which is what a disk sample needs.
    result = subprocess.run(['du', '-sx', '--block-size=1', '--', str(directory)],
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, check=False)
    fields = result.stdout.split()
    if not fields:
        raise ValueError(f'du could not size {directory}')
    return int(fields[0])


def kill_strays(directory):
    """Kill processes still running in or from a scratch directory (some run in their own session)."""
    marker = str(directory)
    for proc in Path('/proc').iterdir():
        if not proc.name.isdigit() or int(proc.name) == os.getpid():
            continue
        try:
            cmdline = (proc / 'cmdline').read_bytes().replace(b'\0', b' ').decode(errors='replace')
            cwd = os.readlink(proc / 'cwd')
        except OSError:
            continue
        if marker in cmdline or cwd.startswith(marker):
            try:
                os.kill(int(proc.name), signal.SIGKILL)
            except OSError:
                pass


def observe(command, directory, cwd, log, env):
    peak = allocated_bytes(directory)
    started = time.monotonic()
    with log.open('wb') as stream, subprocess.Popen(command, cwd=cwd, env=env, stdout=stream,
                                                     stderr=subprocess.STDOUT, start_new_session=True) as child:
        try:
            while True:
                try:
                    exit_code = child.wait(timeout=SAMPLE_SECONDS)
                    seconds = time.monotonic() - started
                    break
                except subprocess.TimeoutExpired:
                    peak = max(peak, allocated_bytes(directory))
        except BaseException:
            if child.poll() is None:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
            kill_strays(directory)
            raise
    if exit_code:
        with log.open('rb') as stream:
            stream.seek(max(0, log.stat().st_size - 12000))
            tail = stream.read().decode(errors='replace')
        raise ValueError(f'{command[0]} exited {exit_code}\n{tail}')
    return seconds, max(peak, allocated_bytes(directory))


def measure(unit, args, commit):
    ident = unit['id']
    with tempfile.TemporaryDirectory(prefix=f'l4-time-{ident}-', dir=args.scratch_parent,
                                     ignore_cleanup_errors=True) as name:
        scratch = Path(name)
        clone = scratch / 'clone'
        cache = scratch / 'xdg-cache'
        mathlib_cache = scratch / 'mathlib-cache'
        tmp = scratch / 'tmp'
        for directory in (cache, mathlib_cache, tmp):
            directory.mkdir()
        env = dict(os.environ, XDG_CACHE_HOME=str(cache), MATHLIB_CACHE_DIR=str(mathlib_cache),
                   TMPDIR=str(tmp), L4_LEAN_THREADS=str(args.threads))
        for variable in ('GIT_DIR', 'GIT_WORK_TREE', 'GIT_COMMON_DIR'):
            env.pop(variable, None)
        clone_seconds, clone_peak = observe(
            ['git', 'clone', '--no-local', '--no-tags', '--depth=1', '--', str(REPO), str(clone)],
            scratch, scratch, scratch / 'clone.log', env)
        if git('-C', str(clone), 'rev-parse', 'HEAD') != commit:
            raise ValueError('HEAD changed before the cold clone')
        clone_lean = clone / 'lean'
        for filename in ('verify.py', 'checks.py', 'projects.json', 'expected_axioms.json', 'PROVENANCE.json'):
            if (clone_lean / filename).read_bytes() != (ROOT / filename).read_bytes():
                raise ValueError(f'{filename} differs from committed HEAD; time the committed build inputs')
        cloned_unit = load_catalogue(path=clone_lean / 'checks.json').get(ident)
        if cloned_unit is None or any(cloned_unit[field] != unit[field] for field in
                                      ('claims', 'projects', 'closure_modules')):
            raise ValueError(f'{ident} differs from committed HEAD; time the committed catalogue')
        if next(clone_lean.rglob('.lake'), None):
            raise ValueError(f'{ident}: fresh checkout already has a .lake directory')

        receipt_root = clone_lean / 'receipts'
        before = set(receipt_root.glob('*/receipt.json'))
        seconds, peak = observe([sys.executable, '-B', 'lean/verify.py', '--unit', ident, '--no-timeout'],
                                scratch, clone, scratch / 'verify.log', env)
        receipts = set(receipt_root.glob('*/receipt.json')) - before
        if len(receipts) != 1:
            raise ValueError(f'{ident}: timed run must write exactly one receipt')
        receipt_path = receipts.pop()
        receipt = json.loads(receipt_path.read_text())
        checked = {pid: sorted(result['profiles']) for pid, result in receipt['projects'].items()}
        if (receipt['status'] != 'partial-pass' or receipt['selection']['units'] != [ident]
                or checked != unit['projects'] or receipt['lean_threads_per_build'] != args.threads):
            raise ValueError(f'{ident}: timed receipt does not match the requested sweep')
        return seconds, max(clone_peak, peak), clone_seconds, receipt_path.parent.name


def machine_description():
    available = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else os.cpu_count()
    cpu = platform.processor() or platform.machine()
    cpuinfo = Path('/proc/cpuinfo')
    if cpuinfo.is_file():
        cpu = next((line.split(':', 1)[1].strip() for line in cpuinfo.read_text().splitlines()
                    if line.startswith('model name') and ':' in line), cpu)
    return {'cpu': cpu, 'available_cpus': available, 'os': platform.system(),
            'kernel': platform.release(), 'architecture': platform.machine()}


def save(units):
    with tempfile.NamedTemporaryFile(mode='w', dir=ROOT, prefix='.checks-', delete=False) as stream:
        temporary = Path(stream.name)
        try:
            json.dump({'schema': 1, 'units': list(units.values())}, stream, indent=2, ensure_ascii=False)
            stream.write('\n')
            stream.flush()
            load_catalogue(path=temporary)
            temporary.chmod(CATALOGUE.stat().st_mode & 0o777)
            temporary.replace(CATALOGUE)
        finally:
            temporary.unlink(missing_ok=True)
    update_readme(units)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads', type=int, required=True, help='Lean worker count for every check')
    parser.add_argument('--scratch-parent', type=Path, required=True, help='existing directory on a spacious scratch drive')
    parser.add_argument('--unit', action='append', help='time selected units (repeatable); default: all runnable units')
    args = parser.parse_args()
    try:
        args.scratch_parent = args.scratch_parent.resolve(strict=True)
        if args.threads < 1 or not args.scratch_parent.is_dir():
            raise ValueError('provide a positive thread count and an existing scratch directory')
        units = load_catalogue()
        selected = dict.fromkeys(args.unit or [ident for ident, unit in units.items() if unit['projects']])
        for ident in selected:
            if ident not in units or not units[ident]['projects']:
                raise ValueError(f'no runnable unit {ident}')
        commit, machine = git('rev-parse', 'HEAD'), machine_description()
        for ident in selected:
            print(f'Timing {ident} at {commit[:12]} with {args.threads} Lean workers', flush=True)
            seconds, peak, clone_seconds, receipt = measure(units[ident], args, commit)
            units[ident].pop('estimate', None)
        units[ident].update(cold_seconds=round(seconds, 2), peak_disk_bytes=peak,
                                measurement={'machine': machine, 'threads': args.threads, 'commit': commit,
                                             'completed_utc': datetime.now(timezone.utc).isoformat(),
                                             'sample_interval_seconds': SAMPLE_SECONDS,
                                             'clone_seconds': round(clone_seconds, 2), 'receipt_id': receipt})
            save(units)
            print(f'{ident}: {runtime(seconds)} verification, {disk_size(peak)} sampled peak', flush=True)
        return 0
    except (OSError, KeyError, ValueError, subprocess.SubprocessError) as exc:
        print(f'FAIL: {exc}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
