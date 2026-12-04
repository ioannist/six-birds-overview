"""Find the article's Lean marks and their claim IDs in its TeX source.

Works the same on the maintainers' annotated source and on the public copy, whose comments keep only the
claim IDs (`% L:<id> ...`; see paper/release/clean_tex.py). A result mark is \\Lf or a table's \\dag (checked in
Lean as stated) or \\Lr or \\ddag (restricted form). The two footnotes that explain the marks (they name
"\\dag{} and \\ddag{}") and Box 1's definitions ("A result marked ...") are not result marks.
Each result mark takes the claim IDs annotated on its own line; a mark on a statement header takes the IDs
annotated anywhere in that statement. Line numbers are those of the public copy, which drops full-line
comments (and the Section 11 blocks when their switch is off).
"""
import re
from pathlib import Path

MARK = re.compile(r'\\(Lf|Lr|dag|ddag)\b')
GRADE = {'Lf': '†', 'dag': '†', 'Lr': '‡', 'ddag': '‡'}
CLAIM = re.compile(r'\bL:([A-Za-z0-9._-]+)')
FOOTNOTE = re.compile(r'\\footnote\{((?:[^{}]|\{[^{}]*\})*)\}')
EXPLAINS_MARKS = re.compile(r'\\dag\{\}\s+and\s+\\ddag\{\}')
DEFINITION = re.compile(r'A result marked \\d?dag')
FULL_COMMENT = re.compile(r'^\s*%')
ENVS = 'theorem|proposition|construction|lemma|corollary'


def code(line):
    """The part of a TeX line before its first unescaped comment sign."""
    return re.split(r'(?<!\\)%', line, maxsplit=1)[0]


def frame_on(manuscript):
    return bool(re.search(r'^\\includeframetransfertrue', (Path(manuscript) / 'main.tex').read_text(), re.M))


def result_marks(text):
    """[(grade, clause text before the mark)] for the result marks in one line of TeX code."""
    if DEFINITION.search(text) or 'newcommand' in text:
        return []
    text = FOOTNOTE.sub(lambda m: '' if EXPLAINS_MARKS.search(m.group(1)) else m.group(0), text)
    marks, start = [], 0
    for match in MARK.finditer(text):
        marks.append((GRADE[match.group(1)], text[start:match.start()]))
        start = match.end()
    return marks


def active_lines(manuscript):
    """Yield (path, line index, public line number, lines) for active lines in \\input order.

    Supports the article's one conditional, \\ifincludeframetransfer ... [\\else ...] \\fi, unnested and
    with no other conditional inside, as paper/release/clean_tex.py assumes.
    """
    manuscript = Path(manuscript)
    frame = frame_on(manuscript)
    seen = set()

    def walk(name):
        path = manuscript / f'{name}.tex'
        if path in seen or not path.is_file():
            return
        seen.add(path)
        lines = path.read_text().splitlines()
        public, branch = 0, None  # None outside the conditional; True/False: if-branch active or not; 'else'
        for index, line in enumerate(lines):
            text = code(line)
            if ('\\ifincludeframetransfer' in text and '\\newif' not in text
                    and not re.fullmatch(r'\\ifincludeframetransfer\s*', text)):
                raise ValueError(f'{path.name}:{index + 1}: the frame conditional must open alone at column 1')
            if re.fullmatch(r'\\ifincludeframetransfer\s*', text):
                if branch is not None:
                    raise ValueError(f'{path.name}:{index + 1}: nested frame conditional')
                branch, public = frame, public + frame
                continue
            if branch is not None and re.search(r'\\if[A-Za-z@]', text):
                raise ValueError(f'{path.name}:{index + 1}: conditional inside the frame block is unsupported')
            if branch is not None and re.match(r'\\else\b', text):
                branch, public = 'else', public + frame
                continue
            if branch is not None and re.match(r'\\fi\b', text):
                branch, public = None, public + frame
                continue
            if branch == 'else' and text.strip():
                raise ValueError(f'{path.name}:{index + 1}: content in the \\else branch of the frame block is unsupported')
            if FULL_COMMENT.match(line):
                continue
            if branch is None or frame:
                public += 1
            if branch is False or branch == 'else':
                continue
            yield path, index, public, lines
            for target in re.findall(r'\\input\{([^}]+)\}', text):
                yield from walk(target)

    yield from walk('main')


def environment_claims(lines, index, name):
    """Claim IDs annotated from line `index` through the end of environment `name`."""
    claims, j = list(CLAIM.findall(lines[index])), index
    while not re.search(rf'\\end\{{{name}\}}', code(lines[j])):
        j += 1
        claims += CLAIM.findall(lines[j])
    return list(dict.fromkeys(claims))


def scan(manuscript):
    """Return (marks, statements) found in the TeX source.

    marks: [{'file', 'line', 'grade', 'clause', 'claims', ['statement']}] in reading order;
    statements: {'S1': {'kind', 'title', 'file', 'line', 'claims'}, ...}.
    """
    manuscript = Path(manuscript)
    marks, statements = [], {}
    for path, index, public, lines in active_lines(manuscript):
        rel, text = path.relative_to(manuscript).as_posix(), code(lines[index])
        statement = re.search(r'\\label\{st:(S\d+)\}', text)
        env = re.match(rf'\s*\\begin\{{({ENVS})\}}', text)
        if statement and env:
            title = re.search(r'\\begin\{[a-z]+\}\[([^\]]*)\]', text)
            statements[statement.group(1)] = {
                'kind': env.group(1), 'file': rel, 'line': public,
                'title': re.sub(r'~?\\cite\{[^}]*\}', '', title.group(1)).strip() if title else '',
                'claims': environment_claims(lines, index, env.group(1))}
        found = result_marks(text)
        if not found:
            continue
        claims = (environment_claims(lines, index, env.group(1)) if env
                  else list(dict.fromkeys(CLAIM.findall(lines[index]))))
        for grade, clause in found:
            entry = {'file': rel, 'line': public, 'grade': grade, 'clause': clause, 'claims': claims}
            if statement:
                entry['statement'] = statement.group(1)
            marks.append(entry)
    return marks, statements


def public_view(marks, statements):
    """The parts of a scan that the public copy determines, for comparison with lean/paper_checks.json."""
    return ([(m['file'], m['line'], m['grade'], tuple(m['claims']), m.get('statement')) for m in marks],
            {s: (v['kind'], v['file'], v['line'], tuple(v['claims'])) for s, v in statements.items()})
