#!/usr/bin/env python3
"""Read and validate the formal check catalogue and render its public table."""
import argparse
import json
import math
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
CATALOGUE = ROOT / 'checks.json'
START = '<!-- BEGIN GENERATED CHECK UNITS -->'
STOP = '<!-- END GENERATED CHECK UNITS -->'


def load_catalogue(plan=None, path=CATALOGUE):
    if plan is None:
        plan = json.loads((path.parent / 'projects.json').read_text())
    catalogue = json.loads(path.read_text())
    if catalogue['schema'] != 1:
        raise ValueError('unsupported check catalogue schema')
    units, assigned = {}, set()
    for unit in catalogue['units']:
        ident = unit['id']
        if not re.fullmatch(r'[a-z0-9][a-z0-9-]*', ident) or ident in units:
            raise ValueError(f'invalid or duplicate check unit {ident}')
        claims = unit['claims']
        if (not isinstance(unit['title'], str) or not unit['title'].strip() or not claims
                or not all(isinstance(sites, list) and sites
                           and all(isinstance(site, str) and site.strip() for site in sites)
                           for sites in claims.values())):
            raise ValueError(f'{ident}: provide a title and a locator for every claim')
        if overlap := assigned.intersection(claims):
            raise ValueError(f'{ident}: claims already assigned: {sorted(overlap)}')
        if unknown := claims.keys() - plan['claims'].keys():
            raise ValueError(f'{ident}: unknown claims {sorted(unknown)}')
        expected = claim_queries(plan, claims)
        projects = unit['projects']
        if projects.keys() != expected.keys() or any(sorted(projects[pid]) != sorted(names)
                                                      for pid, names in expected.items()):
            raise ValueError(f'{ident}: declaration list disagrees with projects.json')
        if expected and any(not plan['claims'][name]['bindings'] for name in claims):
            raise ValueError(f'{ident}: put context without Lean bindings in a separate unit')
        count = unit['closure_modules']
        if type(count) is not int or (count <= 0 if expected else count != 0):
            raise ValueError(f'{ident}: invalid vendored import closure size')
        seconds, disk = unit['cold_seconds'], unit['peak_disk_bytes']
        measured = unit['measurement']
        if seconds is None and disk is None and measured is None:
            pass
        elif (not expected or type(seconds) not in {int, float} or not math.isfinite(seconds) or seconds <= 0
              or type(disk) is not int or disk <= 0 or not isinstance(measured, dict)
              or not measured.get('machine') or type(measured.get('threads')) is not int or measured['threads'] < 1):
            raise ValueError(f'{ident}: invalid timing or disk measurement')
        if (estimate := unit.get('estimate')) is not None and (
                seconds is not None or not isinstance(estimate, dict)
                or type(estimate.get('seconds')) not in {int, float} or estimate['seconds'] <= 0
                or type(estimate.get('disk_bytes')) is not int or estimate['disk_bytes'] <= 0
                or not isinstance(estimate.get('basis'), str) or not estimate['basis'].strip()):
            raise ValueError(f'{ident}: an estimate needs positive seconds and disk, a basis, and no measurement')
        assigned.update(claims)
        units[ident] = unit
    if missing := plan['claims'].keys() - assigned:
        raise ValueError(f'claims missing from the check catalogue: {sorted(missing)}')
    return units


def claim_queries(plan, claims):
    projects = {}
    for claim in claims:
        for pid, declaration in plan['claims'][claim]['bindings']:
            projects.setdefault(pid, set()).add(declaration)
    return projects


def auto_jobs():
    """Parallel builds for this machine: at most four, two CPUs and 6 GiB of memory per build."""
    cpus = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else (os.cpu_count() or 1)
    memory = None
    try:
        for line in Path('/proc/meminfo').read_text().splitlines():
            if line.startswith('MemAvailable:'):
                memory = int(line.split()[1]) * 1024
    except OSError:
        pass
    if memory is None:
        try:
            memory = os.sysconf('SC_PHYS_PAGES') * os.sysconf('SC_PAGE_SIZE')
        except (ValueError, OSError):
            memory = 8 * 1024 ** 3
    return max(1, min(4, cpus // 2, int(memory // (6 * 1024 ** 3))))


def lean_threads(jobs):
    if jobs < 1:
        raise ValueError('--jobs must be positive')
    if 'L4_LEAN_THREADS' in os.environ:
        threads = int(os.environ['L4_LEAN_THREADS'])
        if threads < 1:
            raise ValueError('L4_LEAN_THREADS must be a positive integer')
        return threads
    cpus = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else (os.cpu_count() or 1)
    return max(1, min(8, cpus // jobs))


def runtime(seconds):
    if seconds is None:
        return 'Unmeasured'
    if seconds < 60:
        return f'{seconds:.1f} s'
    if seconds < 3600:
        return f'{seconds / 60:.1f} min'
    return f'{seconds / 3600:.1f} h'


def disk_size(size):
    if size is None:
        return 'Unmeasured'
    if size < 1024 ** 3:
        return f'{size / 1024 ** 2:.1f} MiB'
    return f'{size / 1024 ** 3:.1f} GiB'


def full_warning(units):
    active = [unit for unit in units.values() if unit['projects']]
    if active and all(unit['cold_seconds'] is not None for unit in active):
        estimate = (f'Cold-unit totals: {runtime(sum(unit["cold_seconds"] for unit in active))}, '
                    f'{disk_size(sum(unit["peak_disk_bytes"] for unit in active))} summed peak allocations.')
    else:
        estimate = 'Untraced full-run time and disk are unmeasured.'
    return ('WARNING: full formal verification builds every project. See make checks for smaller runs.\n'
            + estimate + '\nThe traced serial full audit has a planning estimate of about three days and 150 GB.')


def show_units(units):
    for unit in units.values():
        print(f'{unit["id"]} — {unit["title"]} ({unit["closure_modules"]} vendored modules)')
        if unit['projects']:
            print(f'  make check UNIT={unit["id"]} • {" • ".join(timing(unit))}')
            print(f'  Projects: {", ".join(unit["projects"])}')
        else:
            print('  Context only. No Lean check.')
        for claim, sites in unit['claims'].items():
            print(f'  {claim}: {", ".join(sites)}')


def paper_sets():
    path = ROOT / 'paper_checks.json'
    if not path.is_file():
        return set(), set()
    sets = json.loads(path.read_text())['sets']
    return set(sets['theorems']['claims']), set(sets['paper']['claims'])


def timing(unit):
    """Measured cold time and disk, else the recorded estimate marked as such."""
    if unit['cold_seconds'] is not None:
        return runtime(unit['cold_seconds']), disk_size(unit['peak_disk_bytes'])
    estimate = unit.get('estimate')
    if not estimate:
        return 'Unmeasured', 'Unmeasured'
    return f'≈ {runtime(estimate["seconds"])} (est.)', f'≈ {disk_size(estimate["disk_bytes"])} (est.)'


def markdown_table(units):
    theorems, paper = paper_sets()
    lines = [START, '', '| Unit and claim locators | Command | Selected by | Vendored modules | Cold time | Peak disk |',
             '| --- | --- | --- | ---: | --- | --- |']
    for unit in units.values():
        claims = '<br>'.join(f'`{claim}` ({", ".join(sites)})' for claim, sites in unit['claims'].items())
        label = f'**{unit["title"]}**<br>{claims}'
        names, total = set(unit['claims']), len(unit['claims'])
        member = ', '.join(f'`{label}` ({len(names & chosen)} of {total})' for label, chosen in
                           (('check-theorems', theorems), ('check-paper', paper)) if names & chosen) or 'Ledger only'
        if unit['projects']:
            command = f'`make check UNIT={unit["id"]}`'
            elapsed, disk = timing(unit)
        else:
            command, member, elapsed, disk = 'Context only', '—', '—', '—'
        lines.append(f'| {label} | {command} | {member} | {unit["closure_modules"]} | {elapsed} | {disk} |')
    return '\n'.join([*lines, '', STOP])


def update_readme(units, *, check=False):
    path = ROOT.parent / 'paper/release/README.md'
    if not path.is_file():
        path = ROOT.parent / 'README.md'
    text = path.read_text()
    if text.count(START) != 1 or text.count(STOP) != 1 or text.index(START) >= text.index(STOP):
        raise ValueError('README must contain one pair of generated check-table markers')
    start, stop = text.index(START), text.index(STOP) + len(STOP)
    revised = text[:start] + markdown_table(units) + text[stop:]
    if revised == text:
        return
    if check:
        raise ValueError('stale README check table; run make checks-docs')
    path.write_text(revised)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    operation = parser.add_mutually_exclusive_group()
    operation.add_argument('--write-readme', action='store_true')
    operation.add_argument('--check-readme', action='store_true')
    args = parser.parse_args()
    try:
        units = load_catalogue()
        if args.write_readme or args.check_readme:
            update_readme(units, check=args.check_readme)
        else:
            show_units(units)
        return 0
    except (OSError, KeyError, ValueError) as exc:
        print(f'FAIL: {exc}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
