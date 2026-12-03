"""Decision 42 checks over the direction of Lean and Lake dependencies."""
from collections import defaultdict, deque
import json
import os
from pathlib import Path, PurePosixPath
import re
import tomllib

POLICY_FILE = 'excluded_developments.json'
IGNORED = {'.git', '.lake', '__pycache__', 'receipts'}
IDENT = r'(?:«[^»\n]+»|[^\W\d][\w\u2080-\u209f\'’]*)'
NAME = re.compile(rf'{IDENT}(?:\.{IDENT})*')
TRIVIA = re.compile(r'\s+|--[^\n]*|/-')
BLOCK = re.compile(r'/-|-/')
COMMENT_OR_STRING = re.compile(r'--[^\n]*|/-|(?:r(?P<raw>\#*)")|"(?:\\.|[^"\\])*"', re.S)
MENTION = re.compile(r'\b(?:Navier|Riemann(?: Hypothesis)?|GEMFN|GEM|Birch|Bloch[–-]Kato|'
                     r'consciousness|alignment|jagged competence)\b|P\s*(?:≠|!=|vs\.?)[ \t]*NP', re.I)
LEAN_REQUIRE = re.compile(
    rf'^\s*(?P<keyword>require)\s+(?P<name>{IDENT}|"(?:\\.|[^"\\])*")'
    rf'(?:\s*/\s*(?P<scoped>{IDENT}|"(?:\\.|[^"\\])*"))?'
    r'(?:\s+from\s+(?P<git>git\s+)?(?P<location>"(?:\\.|[^"\\])*"))?',
    re.M)


def block_end(text, start):
    depth = 1
    for match in BLOCK.finditer(text, start + 2):
        depth += 1 if match[0] == '/-' else -1
        if not depth:
            return match.end()
    return len(text)


def noncode(text):
    """Yield comment and string spans, marking which are comments."""
    pos = 0
    while match := COMMENT_OR_STRING.search(text, pos):
        pos = match.end()
        if match[0] == '/-':
            pos = block_end(text, match.start())
            yield match.start(), pos, True
        elif match[0].startswith('--'):
            yield match.start(), pos, True
        else:
            if match['raw'] is not None:
                end = text.find('"' + match['raw'], pos)
                pos = end + len(match['raw']) + 1 if end >= 0 else len(text)
            yield match.start(), pos, False


def header_tokens(text):
    pos = 0
    while True:
        while trivia := TRIVIA.match(text, pos):
            pos = block_end(text, pos) if trivia[0] == '/-' else trivia.end()
        if not (match := NAME.match(text, pos)):
            return
        yield match[0], pos
        pos = match.end()


def imports(text):
    """Parse Lean's module header. Later commands, strings and prose are irrelevant."""
    tokens = header_tokens(text)
    for token, pos in tokens:
        if token in {'module', 'prelude', 'public', 'private', 'meta'}:
            continue
        if token != 'import':
            return
        module, _ = next(tokens, ('', 0))
        if module == 'all':
            module, _ = next(tokens, ('', 0))
        if not module:
            return
        yield re.sub(r'«([^.»]+)»', r'\1', module), text.count('\n', 0, pos) + 1


def lake_requirements(path, text):
    if path.name == 'lakefile.toml':
        return tomllib.loads(text).get('require', [])
    if path.name == 'lake-manifest.json':
        return json.loads(text).get('packages', [])
    spans = list(noncode(text))
    for start, stop, comment in reversed(spans):
        if comment:
            text = text[:start] + re.sub(r'[^\n]', ' ', text[start:stop]) + text[stop:]
    rows = []
    for match in LEAN_REQUIRE.finditer(text):
        if any(start <= match.start('keyword') < stop for start, stop, _ in spans):
            continue
        name = (match['scoped'] or match['name']).strip('«»"')
        field = 'git' if match['git'] else 'path'
        rows.append({'name': name, field: json.loads(match['location']) if match['location'] else ''})
    return rows


def source_belongs(record, development):
    if not record:
        return False
    path = PurePosixPath(record['repo']) / record['path']
    if path.suffix == '.lean':
        path = path.with_suffix('')
    return any(path.is_relative_to(prefix) for prefix in development.get('source_roots', []))


def leaf_repository(url):
    return url.rstrip('/').rsplit('/', 1)[-1].removesuffix('.git').casefold()


def path_belongs(path, prefix):
    """Match an owning subtree at component boundaries, including absolute path requirements."""
    parts = PurePosixPath(path).parts
    scope = PurePosixPath(prefix).parts
    return any(parts[i:i + len(scope)] == scope for i in range(len(parts)))


def package_work(row, policy):
    dest = row.get('path') or row.get('dir') or row.get('subDir') or ''
    url = row.get('git') or row.get('url') or ''
    source = '/'.join((leaf_repository(url), dest)) if url else dest
    for entry in policy:
        if (row['name'] in entry.get('packages', [])
                or url and leaf_repository(url) in entry.get('repositories', [])
                or any(path_belongs(source, prefix) for prefix in entry.get('source_roots', []))
                or not url and any(path_belongs(dest, repo) for repo in entry.get('repositories', []))):
            return entry['work']
    return None


def module_work(name, provenance, policy):
    for entry in policy:
        if (any(name == term or name.startswith(term + '.') for term in entry.get('modules', []))
                or source_belongs(provenance, entry)):
            return entry['work']
    return None


def module_exclusion(name, location, provenance, policy, umbrellas):
    pin = provenance.get(location[0]) if location else None
    if work := module_work(name, pin, policy):
        return (name,), work
    if not location and name in umbrellas:
        endpoint, work = umbrellas[name]
        return (name, endpoint), work
    return None


def dependency_chain(start, imports_by_module, excluded_imports):
    """Return one shortest outgoing import chain to an excluded development."""
    visited = {start}
    pending = deque([(start, (start,))])
    while pending:
        module, chain = pending.popleft()
        for target in imports_by_module.get(module, ()):
            if target in excluded_imports:
                tail, work = excluded_imports[target]
                return (*chain, *tail), work
            if target not in visited:
                visited.add(target)
                pending.append((target, (*chain, target)))
    return None


def check(root, plan, provenance, *, notes=False):
    """Check direct edges and cite transitive import chains from planned declarations."""
    policy = json.loads((root / POLICY_FILE).read_text())
    lean_sources = defaultdict(dict)
    dependencies = defaultdict(set)
    hits, information = [], {}
    config_files, source_files = 0, 0
    for directory, dirs, names in os.walk(root):
        dirs[:] = sorted(set(dirs) - IGNORED)
        folder = Path(directory)
        for name in sorted(names):
            file = folder / name
            relative = file.relative_to(root).as_posix()
            if name in {'lakefile.toml', 'lakefile.lean', 'lake-manifest.json'}:
                config_files += 1
                for row in lake_requirements(file, file.read_text()):
                    if work := package_work(row, policy):
                        hits.append(f'{relative} → Lake dependency {row["name"]} ({work})')
                    target = row.get('path') or row.get('dir')
                    if target and not (row.get('git') or row.get('url')):
                        path = (folder / target).resolve()
                        if path.is_relative_to(root):
                            dependencies[folder].add(path)
            elif file.suffix == '.lean':
                source_files += 1
                parent = next((p for p in file.parents if any((p / item).is_file()
                               for item in ('lakefile.toml', 'lakefile.lean'))), root)
                module = '.'.join(file.relative_to(parent).with_suffix('').parts)
                text = file.read_text()
                lean_sources[parent][module] = (relative, list(imports(text)))
                if notes:
                    mentions = {hit[0].casefold() for a, b, comment in noncode(text) if comment
                                for hit in MENTION.finditer(text, a, b)}
                    if mentions:
                        information[relative] = sorted(mentions)
    umbrellas = {name: (target, entry['work']) for entry in policy
                 for name, target in entry.get('upstream_umbrellas', {}).items()}
    # Every standalone package also gets examined for outbound edges.
    for package in sorted(set(lean_sources) | set(dependencies)):
        scope, pending = {package}, [package]
        while pending:
            for target in dependencies[pending.pop()] - scope:
                scope.add(target)
                pending.append(target)
        locally_visible = {name: source for dep in sorted(scope - {package})
                           for name, source in lean_sources[dep].items()}
        locally_visible.update(lean_sources[package])
        bad_modules = {}
        graph = {}
        for name, (path, edges) in locally_visible.items():
            graph[name] = [item for item, _ in edges]
            for target, line in edges:
                if result := module_exclusion(target, locally_visible.get(target), provenance, policy, umbrellas):
                    bad_modules[target] = result
                    if name in lean_sources[package]:
                        chain, work = result
                        hits.append(f'{path}:{line} → {" → ".join(chain)} ({work})')
        for spec in plan['projects'].values():
            if not spec.get('directory') or root / spec['directory'] != package:
                continue
            for declaration, module in spec['queries'].items():
                # The generated axiom sweep imports each query root directly.
                result = module_exclusion(module, locally_visible.get(module), provenance, policy, umbrellas)
                if result is None and bad_modules:
                    result = dependency_chain(module, graph, bad_modules)
                if result:
                    chain, work = result
                    hits.append(f'{declaration} → {" → ".join(chain)} ({work})')
    return sorted(set(hits)), information, source_files, config_files
