#!/usr/bin/env python3
"""Reject file lookup attempts outside the minimal plain-clone filesystem."""
import argparse
import ast
from collections import deque
import os
from pathlib import Path
import re
import sys

PREFIXES = ('/clone', '/elan', '/cache', '/trace', '/tmp', '/reviewer', '/usr', '/bin', '/sbin', '/lib',
            '/lib32', '/lib64', '/dev', '/proc', '/etc/ssl', '/etc/pki', '/sys/devices/system/cpu', '/sys/fs/cgroup')
EXACT = {'/', '/etc', '/sys', '/proc', '/etc/resolv.conf', '/etc/hosts', '/etc/nsswitch.conf', '/etc/ld.so.cache',
         '/etc/ld.so.preload', '/etc/localtime', '/etc/passwd', '/etc/group', '/etc/host.conf', '/etc/gai.conf'}
EVENT = re.compile(r'^\s*(\d+)\s+(.*)$')
CALL = re.compile(r'^(\w+)\((.*)\)\s+=\s+(.*)$')
RESUME = re.compile(r'^<\.\.\. (\w+) resumed>(.*)$')
ENTRY = re.compile(r'^(\w+)\(')
EXIT = re.compile(r'^\+\+\+ (?:exited with \d+|killed by SIG[A-Z0-9_+]+(?: \(core dumped\))?) \+\+\+$')
UNFINISHED = ' <unfinished ...>'
DETACHED = ' <detached ...>'
ARG = re.compile(r'"(?:[^"\\]|\\.)*"|[^,<>"\s]+<[^>]*>|[^,\s]+')
FD_PATH = re.compile(r'(?:\d+|AT_FDCWD)<(/[^>]*)>')
DIR_FD = re.compile(r'(?:AT_FDCWD|-?\d+)')
FORK = {'clone', 'clone3', 'fork', 'vfork'}
ONE = {'open', 'creat', 'access', 'stat', 'lstat', 'statfs', 'readlink', 'execve', 'chdir', 'chroot', 'unlink',
       'mkdir', 'rmdir', 'chmod', 'chown', 'lchown', 'truncate', 'utime', 'utimes', 'mknod', 'umount2',
       'getxattr', 'lgetxattr', 'setxattr', 'lsetxattr', 'listxattr', 'llistxattr', 'removexattr', 'lremovexattr',
       'acct', 'chflags', 'uselib', 'swapon', 'swapoff', 'quotactl'}
AT = {'openat', 'openat2', 'newfstatat', 'statx', 'fstatat64', 'faccessat', 'faccessat2', 'readlinkat', 'execveat',
      'unlinkat', 'mkdirat', 'fchmodat', 'fchmodat2', 'fchownat', 'utimensat', 'futimesat', 'mknodat',
      'name_to_handle_at', 'open_tree', 'fspick'}
TWO = {'link', 'rename'}
TWO_AT = {'linkat', 'renameat', 'renameat2', 'move_mount'}


def events(lines):
    # Restore syscall-entry ordering without retaining the whole parallel trace.
    pending, ready = {}, deque()
    for entry in lines:
        if not (item := EVENT.match(entry)):
            if entry.strip():
                raise ValueError(f'file-trace event has no PID: {entry.rstrip()}')
            continue
        pid, text = int(item[1]), item[2]
        if text.startswith('--- '):
            continue
        if EXIT.fullmatch(text):
            if event := pending.pop(pid, None):
                event[3] = True
                event[4] = True
        elif text.startswith('+++ '):
            raise ValueError(f'unparseable trace exit for PID {pid}: {text}')
        elif m := RESUME.fullmatch(text):
            event = pending.pop(pid, None)
            if event is None or event[1] != m[1]:
                raise ValueError(f'unpaired trace event: {entry}')
            event[2] += m[2]
            event[3] = True
        elif text.endswith(DETACHED):
            raise ValueError(f'detached file-trace event for PID {pid}: {text}')
        elif text.endswith(UNFINISHED):
            if not (start := ENTRY.match(text)):
                raise ValueError(f'unidentified unfinished file-trace event for PID {pid}: {text}')
            if pid in pending:
                raise ValueError(f'overlapping trace events for PID {pid}')
            event = [pid, start[1], text.removesuffix(UNFINISHED), False, False]
            pending[pid] = event
            ready.append(event)
        elif pid in pending:
            raise ValueError(f'overlapping trace events for PID {pid}: {text}')
        else:
            ready.append((pid, None, text, True, False))
        while ready and ready[0][3]:
            event_pid, _, syscall, _, terminated = ready.popleft()
            yield event_pid, syscall, terminated
    if pending:
        entries = ', '.join(f'PID {pid} {event[1]}' for pid, event in pending.items())
        raise ValueError(f'incomplete file-trace events: {entries}')


def descriptor_path(token):
    if match := FD_PATH.fullmatch(token):
        return os.path.normpath(match[1])
    return None


def path_at(args, index, cwd, relative_to=None):
    token = args[index]
    if token == 'NULL':
        path = ''
    elif not token.startswith('"') or token.endswith('...'):
        raise ValueError(f'unresolved file path argument {token}')
    else:
        path = ast.literal_eval(token)
    if os.path.isabs(path):
        return os.path.normpath(path)
    base = cwd
    if relative_to is not None and args[relative_to] != 'AT_FDCWD':
        if not (base := descriptor_path(args[relative_to])):
            raise ValueError(f'unresolved directory descriptor {args[relative_to]} for {path!r}')
    if not path and relative_to is None:
        return None
    return os.path.normpath(os.path.join(base, path))


def unfinished_arguments(call, arguments):
    """Read all path-bearing arguments before an interrupted syscall's outputs."""
    descriptors = ()
    if call in AT:
        count, descriptors = 2, (0,)
    elif call in TWO_AT:
        count, descriptors = 4, (0, 2)
    elif call == 'symlinkat':
        count, descriptors = 3, (1,)
    elif call in ONE or call == 'fchdir':
        count = 1
    elif call in TWO or call in {'symlink', 'inotify_add_watch'}:
        count = 2
    else:
        raise ValueError(f'cannot verify unfinished syscall {call}')
    args = []
    tail = arguments.lstrip()
    for index in range(count):
        token = ARG.match(tail)
        if not token:
            raise ValueError(f'missing arguments in unfinished {call}: {arguments}')
        args.append(token[0])
        tail = tail[token.end():].lstrip()
        if (index + 1 < count or tail) and not tail.startswith(','):
            raise ValueError(f'unparseable arguments in unfinished {call}: {arguments}')
        tail = tail.removeprefix(',').lstrip()
    for index in descriptors:
        if not (DIR_FD.fullmatch(args[index]) or FD_PATH.fullmatch(args[index])):
            raise ValueError(f'unparseable directory descriptor in unfinished {call}: {args[index]}')
    return args


def audit(lines):
    active = {}
    outside = set()
    observed = 0
    for pid, text, terminated in events(lines):
        if terminated:
            start = ENTRY.match(text)
            call, result = start[1], '?'
            args = unfinished_arguments(call, text[start.end():])
        else:
            if not (match := CALL.match(text)):
                raise ValueError(f'unparseable file-trace event for PID {pid}: {text}')
            call, arguments, result = match.groups()
            args = ARG.findall(arguments)
        observed += 1
        cwd = active.setdefault(pid, '/clone')
        success = not result.startswith(('-1 ', '?'))
        paths = []
        if call in FORK:
            if result.isdigit() and int(result) > 0:
                active[int(result)] = cwd
        elif call in ONE:
            paths = [path_at(args, 0, cwd)]
        elif call in AT:
            paths = [path_at(args, 1, cwd, 0)]
        elif call in TWO:
            paths = [path_at(args, 0, cwd), path_at(args, 1, cwd)]
        elif call in TWO_AT:
            paths = [path_at(args, 1, cwd, 0), path_at(args, 3, cwd, 2)]
        elif call in {'symlink', 'symlinkat'}:
            destination = path_at(args, 1, cwd) if call == 'symlink' else path_at(args, 2, cwd, 1)
            paths = [destination, path_at(args, 0, os.path.dirname(destination))]
        elif call == 'fchdir' and (success or terminated):
            if not (path := descriptor_path(args[0])):
                raise ValueError(f'unresolved fchdir descriptor {args[0]}')
            paths = [path]
        elif call == 'inotify_add_watch':
            paths = [path_at(args, 1, cwd)]
        elif call not in {'getcwd', 'fchdir'}:
            raise ValueError(f'unhandled file-trace syscall {call}')
        if terminated and (not paths or any(path is None for path in paths)):
            raise ValueError(f'unresolved path in unfinished {call} for PID {pid}: {text}')
        # strace's symlink-resolved fd annotation captures the actual opened file.
        if call in {'open', 'openat', 'openat2', 'creat'} and (fd := FD_PATH.match(result)):
            paths.append(os.path.normpath(fd[1]))
        for path in paths:
            if path and path not in EXACT and not any(path == prefix or path.startswith(prefix + '/') for prefix in PREFIXES):
                outside.add((call, path))
        if call in {'chdir', 'fchdir'} and success and paths[0]:
            active[pid] = paths[0]
    if not observed:
        raise ValueError('file trace is empty')
    return outside


def selftest():
    cases = [
        ('root descriptor with relative dot', 'openat(4</>, ".", O_RDONLY|O_DIRECTORY) = 5</>', set()),
        ('descriptor inside the clone', 'openat(4</clone/lean>, "verify.py", O_RDONLY) = 5</clone/lean/verify.py>', set()),
        ('descriptor outside allowed mounts', 'openat(4</home/repos>, ".", O_RDONLY) = -1 EACCES (Permission denied)',
         {('openat', '/home/repos')}),
        ('annotated working directory', 'openat(AT_FDCWD</clone>, "lean/verify.py", O_RDONLY) = 4</clone/lean/verify.py>', set()),
        ('root descriptor resolving outside', 'openat(4</>, "home/repos", O_RDONLY) = -1 EACCES (Permission denied)',
         {('openat', '/home/repos')}),
        ('descriptor metadata outside allowed mounts', 'newfstatat(4</outside>, "", {}, AT_EMPTY_PATH) = 0',
         {('newfstatat', '/outside')}),
        ('null pathname on a descriptor outside allowed mounts', 'utimensat(4</outside>, NULL, NULL, 0) = 0',
         {('utimensat', '/outside')}),
        ('opened object outside allowed mounts', 'openat(4</clone>, "link", O_RDONLY) = 5</outside> (deleted)',
         {('openat', '/outside')}),
        ('change to root via descriptor', 'fchdir(4</>) = 0\n12 open("home/repos", O_RDONLY) = -1 EACCES',
         {('open', '/home/repos')}),
        ('interleaved resumed calls inside allowed mounts',
         'openat(4</clone>, "lean/verify.py", O_RDONLY <unfinished ...>\n'
         '14 stat("/cache/packages",  <unfinished ...>\n'
         '14 <... stat resumed>{st_mode=S_IFDIR}) = 0\n'
         '12 <... openat resumed>) = 5</clone/lean/verify.py>', set()),
        ('interleaved resumed call outside allowed mounts',
         'openat(4</clone>, "lean/verify.py", O_RDONLY <unfinished ...>\n'
         '14 openat(4</>, "home/repos", O_RDONLY <unfinished ...>\n'
         '14 <... openat resumed>) = -1 EACCES (Permission denied)\n'
         '12 <... openat resumed>) = 5</clone/lean/verify.py>', {('openat', '/home/repos')}),
        ('resumed fork preserves entry order and working directory',
         'chdir("/clone/lean") = 0\n'
         '12 vfork( <unfinished ...>\n'
         '14 access("../Makefile", R_OK) = 0\n'
         '12 <... vfork resumed>) = 14', set()),
        ('unfinished openat followed by own exit',
         'openat(4</clone>, "dir/local.lean", O_RDONLY <unfinished ...>\n'
         '14 stat("/cache/pkg", {}) = 0\n'
         '12 +++ exited with 0 +++', set()),
        ('unfinished execve followed by kill',
         'execve("/usr/bin/tool", ["tool", "arg"],  <unfinished ...>\n'
         '12 --- SIGKILL {si_signo=SIGKILL} ---\n'
         '12 +++ killed by SIGKILL +++', set()),
        ('unfinished stat outside despite own exit',
         'stat("/home/repos/source",  <unfinished ...>\n12 +++ exited with 1 +++',
         {('stat', '/home/repos/source')}),
        ('unfinished renameat checks second path',
         'renameat(4</clone>, "a,b", 5</outside>, "b" <unfinished ...>\n'
         '12 +++ killed by SIGKILL +++', {('renameat', '/outside/b')}),
    ]
    for name, event, expected in cases:
        violations = audit(('12 ' + event).splitlines())
        if violations != expected:
            print(f'FAIL: {name}: got {violations}, expected {expected}', file=sys.stderr)
            return 1
        print(f'{"caught" if expected else "PASS"}  {name}')
    incomplete = [
        ('unidentified syscall', ['12 ???( <unfinished ...>'], 'unidentified unfinished file-trace event for PID 12'),
        ('detached syscall', ['12 ???( <detached ...>'], 'detached file-trace event for PID 12'),
        ('missing resume', ['12 open("/outside", O_RDONLY <unfinished ...>'], 'incomplete file-trace events: PID 12 open'),
        ('other PID exit',
         ['12 open("/clone/local", O_RDONLY <unfinished ...>', '14 +++ exited with 0 +++'],
         'incomplete file-trace events: PID 12 open'),
        ('unfinished without second path even on exit',
         ['12 renameat(4</clone>, "a", 5</clone>, <unfinished ...>', '12 +++ exited with 0 +++'],
         'missing arguments in unfinished renameat'),
        ('truncated path even on exit',
         ['12 open("/clone/local"..., <unfinished ...>', '12 +++ exited with 0 +++'],
         'unparseable arguments in unfinished open'),
        ('unnamed interrupted syscall even on kill',
         ['12 ???( <unfinished ...>', '12 +++ killed by SIGKILL +++'],
         'unidentified unfinished file-trace event for PID 12'),
        ('wrong resume PID', ['12 open("/outside", O_RDONLY <unfinished ...>', '14 <... open resumed>) = -1 EACCES'],
         'unpaired trace event:'),
        ('wrong resume syscall', ['12 open("/outside", O_RDONLY <unfinished ...>', '12 <... stat resumed>) = 0'],
         'unpaired trace event:'),
        ('unparsed trace prefix', ['open("/outside", O_RDONLY) = -1 EACCES'],
         'file-trace event has no PID:'),
        ('unresolved empty-path descriptor', ['12 newfstatat(4, "", {}, AT_EMPTY_PATH) = 0'],
         'unresolved directory descriptor 4'),
    ]
    for name, trace, message in incomplete:
        try:
            audit(trace)
        except ValueError as exc:
            if not str(exc).startswith(message):
                raise
            print(f'caught  {name}')
        else:
            print(f'FAIL: {name} passed', file=sys.stderr)
            return 1
    total = len(cases) + len(incomplete)
    print(f'{total}/{total} trace cases passed')
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('trace', nargs='?', type=Path, help='strace log or its containing trace directory')
    parser.add_argument('--selftest', action='store_true', help='exercise descriptor path and containment checks')
    args = parser.parse_args()
    if args.selftest:
        return selftest()
    if args.trace is None:
        parser.error('a trace log is required')
    trace = args.trace / 'files.log' if args.trace.is_dir() else args.trace
    try:
        with trace.open() as stream:
            violations = audit(stream)
        for call, path in sorted(violations):
            print(f'outside sandbox inputs: {call} {path}', file=sys.stderr)
        if violations:
            return 1
        print('Plain-clone file trace PASS')
        return 0
    except (OSError, IndexError, SyntaxError, ValueError) as exc:
        print(f'FAIL: {exc}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
