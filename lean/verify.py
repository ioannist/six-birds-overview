#!/usr/bin/env python3
"""Build the ledger's Lean targets and check complete axiom profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from datetime import datetime, timezone
from functools import cache
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
import tomllib

import exclusion_check
from receipts import content_hash, file_sha, seal, verify

ROOT = Path(__file__).resolve().parent
DECISION_40_SHA256 = '1e6245a0c77c683f3f34d031c7c1f42c787520f0831180cf156c5c8fb321a6c0'
NEEDLES_COMMIT = '4ae520477314bf1b9b5a7254fc0cdc6157190b91'
FOUNDATIONS_I = 'z18365948-76fa333b'
FOUNDATIONS_I_PIN = 'leanprover/lean4:v4.26.0'
BORN = 'z23261472-d1690c4b'
COSMOLOGY = 'z20713254-1de47970'
AXIOMS = re.compile(r"^'([^\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)
IDENTIFIER = re.compile(r"[\w'.₀-₉]+", re.UNICODE)
HOOKS = (b'native_decide', b'ofReduceBool', b'implemented_by', b'extern')
ADMISSION = re.compile(r'(?<![\w.])(?:sorry|admit|sorryAx)(?![\w.])')
PUBLIC = {
    'mathlib': ('leanprover-community', 'mathlib4'),
    'plausible': ('leanprover-community', 'plausible'),
    'LeanSearchClient': ('leanprover-community', 'LeanSearchClient'),
    'importGraph': ('leanprover-community', 'import-graph'),
    'proofwidgets': ('leanprover-community', 'ProofWidgets4'),
    'aesop': ('leanprover-community', 'aesop'),
    'Qq': ('leanprover-community', 'quote4'),
    'batteries': ('leanprover-community', 'batteries'),
    'Cli': ('leanprover', 'lean4-cli'),
}


def read(path):
    return json.loads(path.read_text())


def contained(relative, base=ROOT):
    path = base / relative
    if Path(relative).is_absolute() or not path.resolve().is_relative_to(ROOT):
        raise ValueError(f'path escapes lean/: {relative}')
    return path


def validate_public(entry):
    name, url, rev = entry['name'], entry['url'], entry['rev']
    parts = PUBLIC.get(name)
    if parts is None or url.removesuffix('/').removesuffix('.git').casefold() != ('https://github.com/' + '/'.join(parts)).casefold():
        raise ValueError(f'public dependency not permitted: {name} {url}')
    if not re.fullmatch(r'[0-9a-f]{40}', rev) or entry.get('inputRev') != rev:
        raise ValueError(f'{name}: dependency is not pinned to a full Git revision')


def validate_config(path):
    config = tomllib.loads((path / 'lakefile.toml').read_text())
    manifest = read(path / 'lake-manifest.json')
    if manifest['name'] != config['name'] or manifest.get('packagesDir') != '.lake/packages':
        raise ValueError(f'{path.name}: Lake manifest does not describe its project')
    entries = {row['name']: row for row in manifest['packages']}
    if len(entries) != len(manifest['packages']):
        raise ValueError(f'{path.name}: duplicate package names')
    for row in entries.values():
        if row['type'] == 'git':
            validate_public(row)
        elif row['type'] == 'path':
            dep = contained(row['dir'], path)
            if not dep.resolve().is_relative_to(ROOT / 'vendor') or not (dep / 'lakefile.toml').is_file():
                raise ValueError(f'{path.name}: unexpected path package {row["dir"]}')
        else:
            raise ValueError(f'{path.name}: unsupported package type {row["type"]}')
    direct = set()
    for req in config.get('require', []):
        row = entries[req['name']]
        direct.add(req['name'])
        if 'path' in req:
            if row['type'] != 'path' or row['dir'] != req['path']:
                raise ValueError(f'{path.name}: manifest path differs from lakefile')
        elif row['type'] != 'git' or row['rev'] != req['rev'] or row['url'] != req['git']:
            raise ValueError(f'{path.name}: manifest revision differs from lakefile')
    if direct != {row['name'] for row in entries.values() if not row['inherited']}:
        raise ValueError(f'{path.name}: direct dependency sets differ')
    return entries


def erase_non_code(source):
    """Ignore line comments, nested block comments and string literals."""
    outside = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"')
    inside = re.compile(r'/-|-/')
    output, last, depth = [], 0, 0
    while match := (inside if depth else outside).search(source, last):
        if not depth:
            output.append(source[last:match.start()])
        depth += (match[0] == '/-') - (match[0] == '-/')
        output.append(' ')
        last = match.end()
    if not depth:
        output.append(source[last:])
    return ''.join(output)


def term_matches(term, name, module):
    candidate_module, separator, candidate_name = term.partition('::')
    if not separator:
        candidate_module, candidate_name = None, candidate_module
    return (candidate_module is None or candidate_module == module) and (name == candidate_name or name.endswith('.' + candidate_name))


def source_authorizations(provenance):
    path = ROOT / 'DECISION_40.json'
    if file_sha(path) != DECISION_40_SHA256:
        raise ValueError('decision 40 authorization inventory changed')
    decision = read(path)
    approved = {relative: row['provenance'] for row in decision['files'].values() for relative in row['vendored_as']}
    for relative, history in approved.items():
        expected = {key: history[key] for key in ('repo', 'path', 'sha256')}
        expected.update(commit=NEEDLES_COMMIT, source_state='committed', decision_40_history=history)
        if provenance.get(relative) != expected:
            raise ValueError(f'{relative}: committed provenance differs from the authorized Needle bytes')
    for relative, record in provenance.items():
        if relative in approved:
            continue
        if record.get('source_state', 'committed') != 'committed':
            raise ValueError(f'{relative}: working-copy provenance is outside decision 40')
        if not re.fullmatch(r'[0-9a-f]{40}', record['commit']):
            raise ValueError(f'{relative}: invalid source commit pin')
    return decision


def validate_inputs(plan, expected):
    ledger = ROOT.parent / 'paper/prep/coverage/lean_claims.csv'
    with ledger.open(newline='') as file:
        rows = list(csv.DictReader(file))
    claims = {row['claim_id']: row for row in rows}
    bindings = content_hash({name: [row['work_id'], row['required'], row['scope']] for name, row in claims.items()})
    if len(claims) != len(rows) or bindings != plan['ledger_bindings_sha256']:
        raise ValueError('Lean claim bindings changed; regenerate and review the artifact plan')
    if claims.keys() != plan['claims'].keys() or expected.keys() != plan['projects'].keys():
        raise ValueError('artifact claim set differs from lean_claims.csv')
    wanted = {pid: set() for pid in plan['projects']}
    for name, row in claims.items():
        bindings = plan['claims'][name]['bindings']
        if row['required'] == 'paper-grade':
            if bindings:
                raise ValueError(f'{name}: artifact bindings for a paper-grade claim')
            continue
        if not bindings:
            raise ValueError(f'{name}: missing declaration bindings')
        declarations = {(decl, plan['projects'][pid]['queries'][decl]) for pid, decl in bindings}
        terms = {term.strip() for term in row['required'].split(';')}
        if (any(not any(term_matches(term, decl, module) for decl, module in declarations) for term in terms)
                or any(not any(term_matches(term, decl, module) for term in terms) for decl, module in declarations)):
            raise ValueError(f'{name}: declaration bindings differ from required ledger names')
        for pid, decl in bindings:
            wanted[pid].add(decl)
    provenance = read(ROOT / 'PROVENANCE.json')
    source_exceptions = source_authorizations(provenance)
    observed = {}
    digest_by_path = {}
    hooks_by_path = {}
    for relative, record in provenance.items():
        path = contained(relative)
        resolved = path.resolve()
        if not resolved.is_relative_to(ROOT / 'vendor'):
            raise ValueError(f'{relative}: source link escapes the vendor tree')
        if resolved not in digest_by_path:
            digest_by_path[resolved] = file_sha(resolved)
            source = resolved.read_bytes()
            hooks_by_path[resolved] = any(marker in source for marker in HOOKS)
            if any(marker in source for marker in (b'sorry', b'admit')) and ADMISSION.search(erase_non_code(source.decode())):
                raise ValueError(f'{relative}: admitted proof in vendored source')
        observed[relative] = digest_by_path[resolved]
        if observed[relative] != record['sha256']:
            raise ValueError(f'{relative}: vendored bytes disagree with pinned provenance')
    sources = set()
    for folder, dirs, files in os.walk(ROOT / 'vendor'):
        dirs[:] = [name for name in dirs if name != '.lake']
        for filename in files:
            if filename.endswith('.lean'):
                sources.add((Path(folder) / filename).relative_to(ROOT).as_posix())
    if sources != observed.keys():
        raise ValueError('vendored Lean source inventory differs from provenance')
    exclusions, _, _, _ = exclusion_check.check(ROOT, plan, provenance)
    if exclusions:
        raise ValueError('excluded Lean or Lake dependencies:\n' + '\n'.join(exclusions))
    inputs = {'ledger_bindings': plan['ledger_bindings_sha256'], 'profiles': content_hash(expected), 'plan': content_hash(plan),
              'provenance': content_hash(provenance), 'verifier': file_sha(Path(__file__)),
              'exclusion_checker': file_sha(Path(exclusion_check.__file__)),
              'exclusion_policy': file_sha(ROOT / exclusion_check.POLICY_FILE)}
    staged = {'sources': content_hash(observed), 'decision_40_provenance_history': source_exceptions, 'configs': {}}
    for pid, spec in plan['projects'].items():
        if expected[pid].keys() != spec['evidence'].keys() or not expected[pid].keys() <= spec['queries'].keys():
            raise ValueError(f'{pid}: expected profile names lack independent evidence')
        if any(axioms != sorted(set(axioms)) or any(ax == 'sorryAx' or ax.endswith('.sorryAx') for ax in axioms)
               for axioms in expected[pid].values()):
            raise ValueError(f'{pid}: invalid expected axiom set')
        if set(spec['queries']) != wanted[pid]:
            raise ValueError(f'{pid}: query names differ from the ledger bindings')
        if not spec.get('directory'):
            continue
        path = contained(spec['directory'])
        entries = validate_config(path)
        paths = [contained(dep['dir'], path).resolve().relative_to(ROOT).as_posix() + '/'
                 for dep in entries.values() if dep['type'] == 'path']
        hooks = {source: digest for source, digest in observed.items()
                 if any(source.startswith(prefix) for prefix in paths) and hooks_by_path[contained(source).resolve()]}
        if hooks != spec['hook_sources']:
            raise ValueError(f'{pid}: compiler-hook source inventory differs')
        if (path / 'lean-toolchain').read_text().strip() != spec['toolchain']:
            raise ValueError(f'{pid}: toolchain changed')
        for relative, digest in spec['configs'].items():
            actual = file_sha(contained(relative))
            if actual != digest:
                raise ValueError(f'{pid}: Lake input changed: {relative}')
            staged['configs'][relative] = actual
    return inputs, staged


def run(command, path, log, env, timeout, *, append=False):
    before = time.monotonic()
    with log.open('a' if append else 'w') as output:
        child = subprocess.Popen(command, cwd=path, env=env, stdout=output, stderr=subprocess.STDOUT,
                                 start_new_session=True)
        try:
            code = child.wait(timeout=timeout)
        except BaseException:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.wait()
            raise
    return code, round(time.monotonic() - before, 2)


def cosmology_batches(batch_size):
    vendor = ROOT / 'vendor' / COSMOLOGY
    compiled = vendor / '.lake/build/lib/lean'
    files = {'.'.join(path.relative_to(vendor).with_suffix('').parts): path
             for path in vendor.rglob('*.lean') if '.lake' not in path.relative_to(vendor).parts}
    imports = re.compile(r'^\s*(?:(?:public|private)\s+)?import\s+(.+)$', re.M)
    dependencies = {name: {item for line in imports.findall(erase_non_code(path.read_text()))
                           for item in line.split()} & files.keys()
                    for name, path in files.items()}
    dependents = {name: set() for name in files}
    for name, prerequisites in dependencies.items():
        for requirement in prerequisites:
            dependents[requirement].add(name)

    @cache
    def priority(name):
        return 1 + max(map(priority, dependents[name]), default=0)

    # Cached output existence only guides scheduling. Each Lake invocation
    # checks the actual target inputs, and the final build checks every target.
    done = {name for name in files if (compiled / Path(*name.split('.')).with_suffix('.olean')).is_file()}
    pending = files.keys() - done
    while pending:
        ready = sorted((name for name in pending if dependencies[name] <= done),
                       key=lambda name: (-priority(name), name))[:batch_size]
        if not ready:
            raise ValueError('Cosmological Constant import graph has no ready module')
        yield ready
        done.update(ready)
        pending.difference_update(ready)


def build_project(pid, command, path, log, env, timeout):
    if pid not in {BORN, COSMOLOGY}:
        return run([*command, 'build'], path, log, env, timeout)
    threads = int(env['LEAN_NUM_THREADS'])
    if pid == BORN:
        batch_size = max(1, min(8, threads))
        census = ROOT / 'vendor' / pid / 'BornCalculus/Census'
        shards = sorted(f'BornCalculus.Census.{file.stem}' for file in census.glob('Shard[0-9][0-9][0-9].lean'))
        if not shards:
            raise ValueError('Born census shards are absent')
        batches = (shards[i:i + batch_size] for i in range(0, len(shards), batch_size))
    else:
        # Keep Lake's worker pool fed when a long certificate outlasts the
        # other modules in its batch. LEAN_NUM_THREADS still limits the pool.
        batches = cosmology_batches(8 * max(1, min(16, threads)))
    started = time.monotonic()
    for index, batch in enumerate(batches, 1):
        with log.open('a') as output:
            print(f'{pid} batch {index}: {", ".join(batch)}', file=output)
        targets = [f'+{module}:olean' for module in batch]
        code, _ = run([*command, 'build', *targets], path, log, env, timeout, append=True)
        if code:
            return code, round(time.monotonic() - started, 2)
    code, _ = run([*command, 'build'], path, log, env, timeout, append=True)
    return code, round(time.monotonic() - started, 2)


def extracted_profiles(output):
    found = {}
    for name, axioms in AXIOMS.findall(output):
        if name in found:
            raise ValueError(f'duplicate axiom output for {name}')
        found[name] = sorted(item.strip() for item in axioms.split(',') if item.strip())
    return found


def public_checkout_revisions(path, env):
    entries = read(path / 'lake-manifest.json')['packages']
    revisions = {}
    for entry in entries:
        if entry['type'] != 'git':
            continue
        name = entry['name']
        directory = contained('.lake/packages/' + name, path)
        args = ['git', '-C', str(directory)]
        head = subprocess.check_output([*args, 'rev-parse', 'HEAD'], text=True, env=env, stderr=subprocess.PIPE).strip()
        dirty = subprocess.run([*args, 'diff', '--no-ext-diff', '--quiet', 'HEAD', '--'], env=env, check=False)
        if head != entry['rev'] or dirty.returncode:
            raise ValueError(f'{name}: checkout differs from the pinned public revision')
        revisions[name] = head
    return revisions


def check_project(pid, spec, baseline, receipts, args, env):
    print(f'{pid}: {spec["toolchain"]}', flush=True)
    output = receipts / pid
    output.mkdir()
    result = {'built': False, 'matched': False, 'profiles': {}, 'toolchain': spec['toolchain']}
    if spec['blocked'] or not spec.get('directory'):
        result['error'] = '; '.join(spec['blocked']) or 'project source is missing'
        return result
    path = contained(spec['directory'])
    try:
        command = ['lake']
        if args.offline:
            pin = spec['toolchain'].split(':')[-1].removeprefix('v')
            if 'leanprover/lean4:v'+pin not in args.installed_toolchains:
                raise ValueError(f'pinned toolchain absent locally: {spec["toolchain"]}')
            options = subprocess.run([*command, '--help'], cwd=path, env=env, text=True,
                                     capture_output=True, timeout=30, check=False)
            if options.returncode:
                raise ValueError(f'pinned Lake unavailable: {options.stderr.strip()}')
            if '--no-cache' in options.stdout:
                command.append('--no-cache')
        if spec['mathlib'] and not args.offline:
            code, result['cache_seconds'] = run([*command, 'exe', 'cache', 'get'], path, output / 'cache.log', env, args.timeout)
            if code:
                raise ValueError(f'Mathlib cache download exited {code}')
        result['public_revisions'] = public_checkout_revisions(path, env)
        result['lean_version'] = subprocess.check_output(['lean', '--version'], cwd=path, env=env, text=True).strip()
        tool = subprocess.check_output(['elan', 'which', 'lean'], cwd=path, env=env, text=True).strip()
        result['lean_sha256'] = file_sha(Path(tool))
        code, result['build_seconds'] = build_project(pid, command, path, output / 'build.log', env, args.timeout)
        if code:
            raise ValueError(f'Lake build exited {code}')
        if result['public_revisions'] != public_checkout_revisions(path, env):
            raise ValueError('public checkouts changed during build')
        result['built'] = True
        sweep = output / 'Axioms.lean'
        modules = sorted(set(spec['queries'].values()))
        if not all(IDENTIFIER.fullmatch(name) for name in [*modules, *spec['queries']]):
            raise ValueError('invalid Lean name in the sweep plan')
        sweep.write_text(''.join(f'import {module}\n' for module in modules) +
                         ''.join(f'#print axioms {name}\n' for name in sorted(spec['queries'])))
        code, result['sweep_seconds'] = run([*command, 'env', 'lean', str(sweep)], path, output / 'axioms.log', env, args.timeout)
        observed = extracted_profiles((output / 'axioms.log').read_text())
        result['profiles'] = observed
        if code or observed.keys() != spec['queries'].keys():
            raise ValueError(f'axiom sweep exited {code}; missing: {sorted(spec["queries"].keys() - observed.keys())}')
        if any(axiom == 'sorryAx' or axiom.endswith('.sorryAx') for axioms in observed.values() for axiom in axioms):
            raise ValueError('transitive axiom sweep depends on sorryAx')
        missing = sorted(set(observed) - baseline.keys())
        drift = sorted(name for name, axioms in observed.items() if name in baseline and baseline[name] != axioms)
        result.update(missing_baselines=missing, profile_differences=drift)
        if missing or drift:
            raise ValueError(f'{len(missing)} missing baselines, {len(drift)} differing profiles')
        result['matched'] = True
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        result['error'] = str(exc)
    result['logs'] = {file.name: file_sha(file) for file in sorted(output.iterdir()) if file.is_file()}
    print(f'{pid}: {result.get("error", "PASS")}', flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--offline', action='store_true', help='require already present exact public packages and caches')
    parser.add_argument('--pending-foundations-i', action='store_true', help='defer only the absent Foundations I pin in the full offline gate')
    parser.add_argument('--project', action='append', help='local diagnostic for specified projects only')
    parser.add_argument('--jobs', type=int, default=1)
    limit = parser.add_mutually_exclusive_group()
    limit.add_argument('--timeout', type=float, default=14400)
    limit.add_argument('--no-timeout', dest='timeout', action='store_const', const=None)
    parser.add_argument('--receipt-directory', type=Path, help='parent directory for dated local diagnostic logs')
    parser.add_argument('--check-inputs', action='store_true')
    args = parser.parse_args()
    try:
        plan, expected = read(ROOT / 'projects.json'), read(ROOT / 'expected_axioms.json')
        inputs, staged = validate_inputs(plan, expected)
        count = len(staged['decision_40_provenance_history']['files'])
        print(f'Needles: {count} source paths pinned to {NEEDLES_COMMIT}; decision 40 readback retained', flush=True)
        if args.check_inputs:
            print(f'{len(plan["projects"])} planned L4 projects; input bindings PASS')
            return 0
        started = datetime.now(timezone.utc)
        if args.receipt_directory and not args.offline:
            raise ValueError('custom receipt directories require offline verification')
        receipts = (args.receipt_directory or ROOT / 'receipts').resolve() / started.strftime('%Y%m%dT%H%M%S.%fZ')
        receipts.mkdir(parents=True)
        env = dict(os.environ)
        for key in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LAKE_HOME', 'LAKE_OVERRIDE_LEAN', 'LAKE_PACKAGES_DIR',
                    'ELAN_TOOLCHAIN', 'GIT_DIR', 'GIT_WORK_TREE', 'GIT_COMMON_DIR'):
            env.pop(key, None)
        env.update(LEAN_NUM_THREADS=os.environ.get('L4_LEAN_THREADS', '2'), GIT_NO_LAZY_FETCH='1',
                   GIT_TERMINAL_PROMPT='0', GIT_OPTIONAL_LOCKS='0')
        if args.offline:
            env['GIT_ALLOW_PROTOCOL'] = ''
            installed = subprocess.check_output(['elan', 'toolchain', 'list'], text=True, env=env)
            args.installed_toolchains = {line.split()[0] for line in installed.splitlines() if line.strip()}
        pending = {}
        if args.pending_foundations_i:
            if not args.offline or args.project:
                raise ValueError('a pending Foundations I requires the full offline gate')
            spec = plan['projects'][FOUNDATIONS_I]
            if not spec.get('directory') or spec['toolchain'] != FOUNDATIONS_I_PIN:
                raise ValueError('Foundations I project or pinned toolchain changed')
            if FOUNDATIONS_I_PIN in args.installed_toolchains:
                raise ValueError('Foundations I toolchain is installed; run the gate without deferral')
            pending[FOUNDATIONS_I] = {'status': 'pending networked toolchain', 'toolchain': FOUNDATIONS_I_PIN,
                                      'queries': sorted(spec['queries'])}
            print(f'{FOUNDATIONS_I}: pending networked toolchain {FOUNDATIONS_I_PIN}', flush=True)
        if not args.project:
            blocked = {pid: spec['blocked'] or ['project source is missing'] for pid, spec in plan['projects'].items()
                       if spec['blocked'] or not spec.get('directory')}
            missing = {pid: sorted(set(spec['queries']) - expected[pid].keys())
                       for pid, spec in plan['projects'].items()
                       if pid not in pending and spec['queries'].keys() - expected[pid].keys()}
            if blocked or missing:
                evidence = {'status': 'blocked', 'started_utc': started.isoformat(), 'input_seal': seal(inputs, staged),
                            'blocked_projects': blocked, 'missing_baselines': missing, 'pending_projects': pending}
                (receipts / 'receipt.json').write_text(json.dumps(evidence, indent=2) + '\n')
                print(f'FAIL: {len(blocked)} blocked projects, {sum(map(len, missing.values()))} missing axiom baselines; '
                      f'{receipts}', file=sys.stderr)
                return 1
        selection = args.project or [pid for pid in plan['projects'] if pid not in pending]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = dict(zip(selection, pool.map(lambda pid: check_project(pid, plan['projects'][pid],
                                      expected.get(pid, {}), receipts, args, env), selection)))
        post_inputs, post_staged = validate_inputs(read(ROOT / 'projects.json'), read(ROOT / 'expected_axioms.json'))
        verify(seal(inputs, staged), post_inputs, post_staged)
        matched = all(row['matched'] for row in results.values())
        status = 'incomplete'
        if matched and not args.project:
            status = 'offline-pass-with-pending-foundations-i' if pending else 'pass'
        evidence = {'status': status, 'started_utc': started.isoformat(), 'input_seal': seal(inputs, staged),
                    'projects': results, 'pending_projects': pending}
        (receipts / 'receipt.json').write_text(json.dumps(evidence, indent=2) + '\n')
        label = receipts.relative_to(ROOT) if receipts.is_relative_to(ROOT) else receipts
        print(f'{sum(r["matched"] for r in results.values())}/{len(results)} axiom sweeps matched; {label}')
        return 0 if matched else 1
    except (OSError, KeyError, ValueError, subprocess.SubprocessError) as exc:
        print(f'FAIL: {exc}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
