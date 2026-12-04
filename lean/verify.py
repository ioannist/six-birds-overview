#!/usr/bin/env python3
"""Build the ledger's Lean targets and check complete axiom profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from datetime import datetime, timezone
import fcntl
import hashlib
from functools import cache
import json
import math
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time
import tomllib

import exclusion_check
import paper_marks
from checks import auto_jobs, claim_queries, full_warning, lean_threads, load_catalogue, runtime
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


def project_dependencies(pid, modules=None):
    vendor = ROOT / 'vendor' / pid
    dependencies = {}
    for folder, dirs, names in os.walk(vendor):
        dirs[:] = [name for name in dirs if name != '.lake']
        for name in names:
            if name.endswith('.lean'):
                path = Path(folder) / name
                module = '.'.join(path.relative_to(vendor).with_suffix('').parts)
                dependencies[module] = {target for target, _ in exclusion_check.imports(path.read_text())}
    if modules is not None:
        if missing := set(modules) - dependencies.keys():
            raise ValueError(f'{pid}: no vendored module for {sorted(missing)}')
        selected, pending = set(), list(modules)
        while pending:
            module = pending.pop()
            if module not in selected and module in dependencies:
                selected.add(module)
                pending.extend(dependencies[module])
        dependencies = {name: dependencies[name] for name in selected}
    return {name: deps & dependencies.keys() for name, deps in dependencies.items()}


def cosmology_batches(batch_size, modules=None):
    compiled = ROOT / 'vendor' / COSMOLOGY / '.lake/build/lib/lean'
    dependencies = project_dependencies(COSMOLOGY, modules)
    files = dependencies.keys()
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
    pending = files - done
    while pending:
        ready = sorted((name for name in pending if dependencies[name] <= done),
                       key=lambda name: (-priority(name), name))[:batch_size]
        if not ready:
            raise ValueError('Cosmological Constant import graph has no ready module')
        yield ready
        done.update(ready)
        pending.difference_update(ready)


CACHE_TIMEOUT = 10800  # seconds for one Mathlib cache download, even under --no-timeout


def mathlib_cache(env, path):
    """Canonical Mathlib cache directory for a build in `path`, the environment that pins it, and its lock file."""
    configured = env.get('MATHLIB_CACHE_DIR')
    directory = Path(configured) if configured else Path(env.get('XDG_CACHE_HOME') or Path.home() / '.cache') / 'mathlib'
    directory = (Path(path) / directory.expanduser()).resolve()  # relative settings are read from Lake's directory
    directory.parent.mkdir(parents=True, exist_ok=True)
    child = dict(env, MATHLIB_CACHE_DIR=str(directory)) if configured else env
    return child, directory.with_name(directory.name + '.lock')


def build_project(pid, command, path, log, env, timeout, modules=None):
    targets = [f'+{module}:olean' for module in modules] if modules is not None else []
    log.write_text(f'Lean worker threads: {env["LEAN_NUM_THREADS"]}\n')
    if pid not in {BORN, COSMOLOGY}:
        return run([*command, 'build', *targets], path, log, env, timeout, append=True)
    threads = int(env['LEAN_NUM_THREADS'])
    if pid == BORN:
        batch_size = max(1, min(8, threads))
        census = ROOT / 'vendor' / pid / 'BornCalculus/Census'
        shards = sorted(f'BornCalculus.Census.{file.stem}' for file in census.glob('Shard[0-9][0-9][0-9].lean'))
        if modules is not None:
            closure = project_dependencies(BORN, modules)
            shards = [module for module in shards if module in closure]
        elif not shards:
            raise ValueError('Born census shards are absent')
        batches = (shards[i:i + batch_size] for i in range(0, len(shards), batch_size))
    else:
        # Keep Lake's worker pool fed when a long certificate outlasts the
        # other modules in its batch. LEAN_NUM_THREADS still limits the pool.
        batches = cosmology_batches(8 * max(1, min(16, threads)), modules)
    started = time.monotonic()
    for index, batch in enumerate(batches, 1):
        with log.open('a') as output:
            print(f'{pid} batch {index}: {", ".join(batch)}', file=output)
        batch_targets = [f'+{module}:olean' for module in batch]
        code, _ = run([*command, 'build', *batch_targets], path, log, env, timeout, append=True)
        if code:
            return code, round(time.monotonic() - started, 2)
    code, _ = run([*command, 'build', *targets], path, log, env, timeout, append=True)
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


PROJECT_TITLES = {}
SHARED_PACKAGES = set()


def local_packages(spec):
    """Resolved directories of a project's local (path) Lake packages."""
    if not spec.get('directory'):
        return []
    manifest = contained(spec['directory']) / 'lake-manifest.json'
    packages = json.loads(manifest.read_text()).get('packages', []) if manifest.is_file() else []
    return [(manifest.parent / entry['dir']).resolve() for entry in packages if entry.get('type') == 'path']


def build_groups(plan, selection):
    """Projects that share a local package build one after another in one worker (in selection order)."""
    parent = {pid: pid for pid in selection}

    def find(pid):
        while parent[pid] != pid:
            parent[pid] = parent[parent[pid]]
            pid = parent[pid]
        return pid

    first = {}
    for pid in selection:
        for directory in local_packages(plan['projects'][pid]):
            if directory in first:
                parent[find(pid)] = find(first[directory])
            else:
                first[directory] = pid
    groups = {}
    for pid in selection:
        groups.setdefault(find(pid), []).append(pid)
    return list(groups.values())


def remove_builds(directories):
    for directory in directories:
        shutil.rmtree(Path(directory) / '.lake', ignore_errors=True)


def load_claim_sets(plan):
    """Read lean/paper_checks.json once, check it against itself, the bindings and the article TeX."""
    raw = (ROOT / 'paper_checks.json').read_bytes()
    data = json.loads(raw)
    if data.get('schema') != 3:
        raise ValueError(f'paper_checks.json: unsupported schema {data.get("schema")!r}')
    marks, statements, sets = data['marks'], data['statements'], data['sets']
    theorems = sorted({claim for entry in statements.values() for claim in entry['claims']})
    paper = sorted(set(theorems) | {claim for mark in marks for claim in mark['claims']})
    if sets['theorems']['claims'] != theorems or sets['paper']['claims'] != paper:
        raise ValueError('paper_checks.json: claim sets disagree with its statement map and mark inventory')
    if any(not mark['claims'] for mark in marks):
        raise ValueError('paper_checks.json: a printed mark has no claim')
    for claim in paper:
        bindings = plan['claims'].get(claim, {}).get('bindings')
        if not bindings or [[row['project'], row['declaration']] for row in data['declarations'][claim]] != bindings:
            raise ValueError(f'paper_checks.json: {claim} disagrees with the Lean bindings in projects.json')
    manuscript = ROOT.parent / 'paper' / 'manuscript'
    if paper_marks.public_view(*paper_marks.scan(manuscript)) != paper_marks.public_view(marks, statements):
        raise ValueError('paper_checks.json: its marks, claims or statements differ from those annotated in '
                         f'{manuscript.relative_to(ROOT.parent)}; regenerate it')
    return data, hashlib.sha256(raw).hexdigest()




def check_project(pid, spec, baseline, receipts, args, env, selected=None):
    print(f'{pid}{PROJECT_TITLES.get(pid, "")}: building with {spec["toolchain"]}', flush=True)
    output = receipts / pid
    output.mkdir()
    result = {'built': False, 'matched': False, 'profiles': {}, 'toolchain': spec['toolchain']}
    if spec['blocked'] or not spec.get('directory'):
        result['error'] = '; '.join(spec['blocked']) or 'project source is missing'
        return result
    path = contained(spec['directory'])
    try:
        queries = (spec['queries'] if selected is None else
                   {name: spec['queries'][name] for name in sorted(selected)})
        modules = sorted(set(queries.values()))
        if not all(IDENTIFIER.fullmatch(name) for name in [*modules, *queries]):
            raise ValueError('invalid Lean name in the sweep plan')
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
            # Parallel downloads share one cache directory and its curl.cfg, so take turns.
            cache_env, lock_path = mathlib_cache(env, path)
            with lock_path.open('a') as lock:
                try:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    print(f'{pid}: waiting for another Mathlib download to finish', flush=True)
                    fcntl.flock(lock, fcntl.LOCK_EX)
                code, result['cache_seconds'] = run([*command, 'exe', 'cache', 'get'], path, output / 'cache.log',
                                                    cache_env, min(args.timeout or CACHE_TIMEOUT, CACHE_TIMEOUT))
            if code:
                raise ValueError(f'Mathlib cache download exited {code} (see {output / "cache.log"})')
        result['public_revisions'] = public_checkout_revisions(path, env)
        result['lean_version'] = subprocess.check_output(['lean', '--version'], cwd=path, env=env, text=True).strip()
        tool = subprocess.check_output(['elan', 'which', 'lean'], cwd=path, env=env, text=True).strip()
        result['lean_sha256'] = file_sha(Path(tool))
        code, result['build_seconds'] = build_project(pid, command, path, output / 'build.log', env, args.timeout,
                                                      modules if selected is not None else None)
        if code:
            raise ValueError(f'Lake build exited {code}')
        if result['public_revisions'] != public_checkout_revisions(path, env):
            raise ValueError('public checkouts changed during build')
        result['built'] = True
        sweep = output / 'Axioms.lean'
        sweep.write_text(''.join(f'import {module}\n' for module in modules) +
                         ''.join(f'#print axioms {name}\n' for name in sorted(queries)))
        code, result['sweep_seconds'] = run([*command, 'env', 'lean', str(sweep)], path, output / 'axioms.log', env, args.timeout)
        observed = extracted_profiles((output / 'axioms.log').read_text())
        result['profiles'] = observed
        if code or observed.keys() != queries.keys():
            raise ValueError(f'axiom sweep exited {code}; missing: {sorted(queries.keys() - observed.keys())}')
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
    if not (args.keep_builds or args.offline) and spec.get('directory'):
        # Each project unpacks its own Mathlib (about 7 GB); the shared download cache stays for reruns.
        # Local packages shared with other projects are removed after the last of them (see build_groups).
        remove_builds([contained(spec['directory']),
                       *(d for d in local_packages(spec) if d not in SHARED_PACKAGES)])
    if 'error' in result:
        print(f'{pid}: FAIL: {result["error"]}\n  logs: {output}', flush=True)
    else:
        print(f'{pid}: PASS ({len(result["profiles"])} declarations)', flush=True)
    return result


def select_checks(args, plan, units):
    """Return the exact sweep and its receipt selection, or None for a full run."""
    project_specs = plan['projects']
    if args.project:
        if unknown := set(args.project) - project_specs.keys():
            raise ValueError(f'unknown projects: {sorted(unknown)}')
        sweep = {pid: set(project_specs[pid]['queries']) for pid in dict.fromkeys(args.project)}
        unit_ids = []
        claims = {name for name, claim in plan['claims'].items() if claim['bindings']
                  and all(decl in sweep.get(pid, ()) for pid, decl in claim['bindings'])}
    else:
        unit_ids = list(dict.fromkeys(args.unit or []))
        if unknown := set(unit_ids) - units.keys():
            raise ValueError(f'unknown check units: {sorted(unknown)}')
        if args.quick is not None:
            if not math.isfinite(args.quick) or args.quick <= 0:
                raise ValueError('the quick threshold must be a positive number of minutes')
            runnable = [unit for unit in units.values() if unit['projects']]
            unit_ids = [unit['id'] for unit in runnable if unit['cold_seconds'] is not None
                        and unit['cold_seconds'] < args.quick * 60]
            seconds = sum(units[name]['cold_seconds'] for name in unit_ids)
            unmeasured = sum(unit['cold_seconds'] is None for unit in runnable)
            print(f'Quick checks: {len(unit_ids)} units, {runtime(seconds)} estimated cold total '
                  f'(threshold {args.quick:g} min; {unmeasured} unmeasured units omitted).', flush=True)
            if not unit_ids:
                return {}, None
        elif not unit_ids and not args.claim:
            return None, None
        if context := [name for name in unit_ids if not units[name]['projects']]:
            raise ValueError(f'context-only units have no Lean declarations: {context}')
        claims = set(args.claim or [])
        if unknown := claims - plan['claims'].keys():
            raise ValueError(f'unknown claims: {sorted(unknown)}')
        if context := [name for name in sorted(claims) if not plan['claims'][name]['bindings']]:
            raise ValueError(f'context-only claims have no Lean declarations: {context}')
        for name in unit_ids:
            claims.update(units[name]['claims'])
        sweep = claim_queries(plan, sorted(claims))
    selection = {'units': unit_ids, 'requested_claims': sorted(set(args.claim or [])),
                 'claim_ids': sorted(claims),
                 'queries': {pid: {decl: project_specs[pid]['queries'][decl] for decl in sorted(names)}
                             for pid, names in sweep.items()}}
    return sweep, selection


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--offline', action='store_true', help='require already present exact public packages and caches')
    parser.add_argument('--pending-foundations-i', action='store_true', help='defer only the absent Foundations I pin in the full offline gate')
    parser.add_argument('--project', action='append', help='local diagnostic for specified projects only')
    parser.add_argument('--unit', action='append', help='check only the named catalogue units (repeatable)')
    parser.add_argument('--claim', action='append', help='check only the named claim IDs (repeatable)')
    parser.add_argument('--set', choices=('theorems', 'paper'),
                        help="check a claim set from paper_checks.json: 'theorems' (statements S1-S15) "
                             "or 'paper' (every result the article marks as checked in Lean)")
    parser.add_argument('--quick', type=float, nargs='?', const=15, metavar='MINUTES',
                        help='check measured units below this cold-runtime threshold (default 15)')
    parser.add_argument('--jobs', type=int, default=1, help='parallel project builds; 0 chooses from CPUs and memory')
    parser.add_argument('--keep-builds', action='store_true',
                        help='keep each project\'s unpacked packages and build products (default: remove them after the check)')
    limit = parser.add_mutually_exclusive_group()
    limit.add_argument('--timeout', type=float, default=14400)
    limit.add_argument('--no-timeout', dest='timeout', action='store_const', const=None)
    parser.add_argument('--receipt-directory', type=Path, help='parent directory for dated local diagnostic logs')
    parser.add_argument('--check-inputs', action='store_true')
    args = parser.parse_args()
    try:
        if args.jobs == 0:
            args.jobs = auto_jobs()
        if args.set:
            if args.project or args.quick is not None:
                raise ValueError('--set cannot be combined with --project or --quick')
            claim_sets, args.set_sha256 = load_claim_sets(read(ROOT / 'projects.json'))
            args.claim = [*(args.claim or []), *claim_sets['sets'][args.set]['claims']]
        if (args.project and (args.unit or args.claim or args.quick is not None)
                or args.quick is not None and (args.unit or args.claim)):
            raise ValueError('--project and --quick cannot be combined with other scope filters')
        plan, expected = read(ROOT / 'projects.json'), read(ROOT / 'expected_axioms.json')
        units = load_catalogue(plan)
        for unit in units.values():
            for pid in unit['projects']:
                title = unit['title'].split(':')[0]
                if pid not in PROJECT_TITLES or len(title) < len(PROJECT_TITLES[pid]) - 3:
                    PROJECT_TITLES[pid] = f' ({title})'
        if args.check_inputs and (args.project or args.unit or args.claim or args.quick is not None):
            raise ValueError('--check-inputs validates all inputs and takes no scope filters')
        sweep, scope = select_checks(args, plan, units)
        if sweep == {} and scope is None:  # no measured quick units
            return 0
        if args.pending_foundations_i and (not args.offline or sweep is not None):
            raise ValueError('a pending Foundations I requires the full offline gate')
        if not args.check_inputs and sweep is None:
            print(full_warning(units), flush=True)
        inputs, staged = validate_inputs(plan, expected)
        count = len(staged['decision_40_provenance_history']['files'])
        if args.check_inputs:
            print(f'Needles: {count} source paths pinned to {NEEDLES_COMMIT}; Decision 40 readback retained', flush=True)
            claim_sets, _ = load_claim_sets(plan)
            print(f'Paper-level sets: {len(claim_sets["marks"])} marks in the article source, '
                  f'{len(claim_sets["sets"]["paper"]["claims"])} claims (check-paper), '
                  f'{len(claim_sets["sets"]["theorems"]["claims"])} claims (check-theorems); consistent', flush=True)
            print(f'{len(plan["projects"])} planned L4 projects; input bindings PASS; '
                  f'{len(units)} units cover {len(plan["claims"])} claims')
            return 0
        started = datetime.now(timezone.utc)
        if args.receipt_directory and not args.offline:
            raise ValueError('custom receipt directories require offline verification')
        if sweep is not None and not args.project:
            # Fewer projects than parallel slots: give each build the spare CPUs.
            args.jobs = max(1, min(args.jobs, len(sweep)))
        threads = lean_threads(args.jobs)
        receipts = (args.receipt_directory or ROOT / 'receipts').resolve() / started.strftime('%Y%m%dT%H%M%S.%fZ')
        receipts.mkdir(parents=True)
        # Keep the full receipt schema stable for existing v1.0 consumers.
        (receipts / 'run.json').write_text(json.dumps({'lean_threads_per_build': threads,
                                                     'parallel_projects': args.jobs}, indent=2) + '\n')
        print(f'Pinned inputs verified. Lean worker threads: {threads} per build; up to {args.jobs} parallel projects', flush=True)
        if scope is not None:
            declarations = sum(map(len, sweep.values()))
            print(f'{("check-" + args.set) if args.set else "Selected checks"}: {len(scope["claim_ids"])} claims, '
                  f'{declarations} declarations in {len(sweep)} projects. Logs and receipt: {receipts}', flush=True)
        env = dict(os.environ)
        for key in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LAKE_HOME', 'LAKE_OVERRIDE_LEAN', 'LAKE_PACKAGES_DIR',
                    'ELAN_TOOLCHAIN', 'GIT_DIR', 'GIT_WORK_TREE', 'GIT_COMMON_DIR'):
            env.pop(key, None)
        # One absolute Elan home for this process, its locks and every child (children run in Lake projects).
        env['ELAN_HOME'] = str(Path(env.get('ELAN_HOME') or Path.home() / '.elan').expanduser().resolve())
        env.update(LEAN_NUM_THREADS=str(threads), GIT_NO_LAZY_FETCH='1',
                   GIT_TERMINAL_PROMPT='0', GIT_OPTIONAL_LOCKS='0')
        if args.offline:
            env['GIT_ALLOW_PROTOCOL'] = ''
            installed = subprocess.check_output(['elan', 'toolchain', 'list'], text=True, env=env)
            args.installed_toolchains = {line.split()[0] for line in installed.splitlines() if line.strip()}
        pending = {}
        if args.pending_foundations_i:
            spec = plan['projects'][FOUNDATIONS_I]
            if not spec.get('directory') or spec['toolchain'] != FOUNDATIONS_I_PIN:
                raise ValueError('Foundations I project or pinned toolchain changed')
            if FOUNDATIONS_I_PIN in args.installed_toolchains:
                raise ValueError('Foundations I toolchain is installed; run the gate without deferral')
            pending[FOUNDATIONS_I] = {'status': 'pending networked toolchain', 'toolchain': FOUNDATIONS_I_PIN,
                                      'queries': sorted(spec['queries'])}
            print(f'{FOUNDATIONS_I}: pending networked toolchain {FOUNDATIONS_I_PIN}', flush=True)
        if sweep is None:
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
        selection = [pid for pid in plan['projects'] if pid not in pending and (sweep is None or pid in sweep)]
        if not args.offline:
            # Install each pinned toolchain once before parallel builds: concurrent first installs race in Elan.
            first = {}
            for pid in selection:
                spec = plan['projects'][pid]
                if spec.get('directory') and not spec['blocked']:
                    first.setdefault(spec['toolchain'], pid)
            elan_home = Path(env['ELAN_HOME'])
            elan_home.mkdir(parents=True, exist_ok=True)
            with (elan_home / 'six-birds-install.lock').open('a') as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)  # also serializes concurrent verifier runs sharing ELAN_HOME
                for toolchain, pid in first.items():
                    print(f'Preparing Lean toolchain {toolchain}', flush=True)
                    log = receipts / 'toolchains.log'
                    code, _ = run(['lean', '--version'], contained(plan['projects'][pid]['directory']), log, env,
                                  3600, append=True)
                    if code:
                        raise ValueError(f'could not install Lean toolchain {toolchain}; see {log}')
        users = {}
        for pid in plan['projects']:
            for directory in local_packages(plan['projects'][pid]):
                users.setdefault(directory, set()).add(pid)
        SHARED_PACKAGES.update(directory for directory, pids in users.items() if len(pids) > 1)

        def check_group(group):
            rows = [(pid, check_project(pid, plan['projects'][pid], expected.get(pid, {}), receipts, args, env,
                                        None if sweep is None or args.project else sweep[pid])) for pid in group]
            if not (args.keep_builds or args.offline):
                remove_builds({d for pid in group for d in local_packages(plan['projects'][pid]) if d in SHARED_PACKAGES
                               and users[d] & set(selection) <= set(group)})
            return rows

        groups = build_groups(plan, selection)
        # Longest first, from the catalogue's measured or estimated unit times, so large builds do not run last.
        cost = {}
        for unit in units.values():
            seconds = unit['cold_seconds'] or (unit.get('estimate') or {}).get('seconds') or 0
            for pid in unit['projects']:
                cost[pid] = max(cost.get(pid, 0), seconds)
        groups.sort(key=lambda group: -sum(cost.get(pid, 0) for pid in group))
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            done = dict(row for rows in pool.map(check_group, groups) for row in rows)
        results = {pid: done[pid] for pid in selection}
        post_inputs, post_staged = validate_inputs(read(ROOT / 'projects.json'), read(ROOT / 'expected_axioms.json'))
        verify(seal(inputs, staged), post_inputs, post_staged)
        if args.set and hashlib.sha256((ROOT / 'paper_checks.json').read_bytes()).hexdigest() != args.set_sha256:
            raise ValueError('lean/paper_checks.json changed during the run')
        matched = all(row['matched'] for row in results.values())
        status = 'incomplete'
        if matched:
            if sweep is None:
                status = 'offline-pass-with-pending-foundations-i' if pending else 'pass'
            elif not args.project:
                status = 'partial-pass'
        evidence = {'status': status, 'started_utc': started.isoformat(), 'input_seal': seal(inputs, staged),
                    'projects': results, 'pending_projects': pending}
        if scope is not None:
            scope['checked_claims'] = [name for name in scope['claim_ids']
                                       if all(results[pid]['matched'] and decl in results[pid]['profiles']
                                              for pid, decl in plan['claims'][name]['bindings'])]
            if args.set:
                scope.update(claim_set=args.set, claim_set_sha256=args.set_sha256)
            evidence.update(partial=True, selection=scope, lean_threads_per_build=threads)
        (receipts / 'receipt.json').write_text(json.dumps(evidence, indent=2) + '\n')
        label = receipts.relative_to(ROOT) if receipts.is_relative_to(ROOT) else receipts
        print(f'{sum(r["matched"] for r in results.values())}/{len(results)} axiom sweeps matched; '
              f'{"partial receipt " if scope is not None else ""}{label}')
        if scope is not None:
            name = ('check-' + args.set) if args.set else 'selected checks'
            declarations = sum(len(r['profiles']) for r in results.values())
            if matched:
                print(f'PASS {name}: {len(scope["checked_claims"])} claims, {declarations} declarations; '
                      f'axioms match lean/expected_axioms.json; no sorry.')
            else:
                failed = [pid for pid, r in results.items() if not r['matched']]
                print(f'FAIL {name}: {len(failed)} of {len(results)} projects failed: {", ".join(failed)}. '
                      f'See cache.log, build.log and axioms.log under {label}/<project>; '
                      f'retry one with make check CLAIM=<id>.')
        return 0 if matched else 1
    except (OSError, KeyError, ValueError, subprocess.SubprocessError) as exc:
        print(f'FAIL: {exc}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
