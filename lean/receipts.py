"""Content identities for isolated build inputs, independent of Lake and L1."""
import hashlib
import json
import os
from pathlib import Path
import stat

SCHEMA = 1


def content_hash(value):
    return hashlib.sha256(json.dumps(value, ensure_ascii=True, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def file_sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def tree_sha(path, exclude=()):
    """Hash relative names, node kinds, executable bits and file bytes.

    Follow links to their actual inputs. Materializing a link during extraction
    preserves its identity when its target content and executable mode agree.
    """
    omitted = set(exclude)
    entries = []

    def walk(entry, name, ancestors):
        if entry.is_symlink() and not entry.exists():
            entries.append((name, 'dangling-link', os.readlink(entry)))
            return
        info = entry.stat()
        if stat.S_ISDIR(info.st_mode):
            inode = (info.st_dev, info.st_ino)
            if inode in ancestors:
                raise ValueError(f'cyclic build input link at {entry}')
            entries.append((name, 'directory'))
            for child in sorted(entry.iterdir()):
                if child.name not in omitted:
                    walk(child, f'{name}/{child.name}', ancestors | {inode})
        elif stat.S_ISREG(info.st_mode):
            before = (info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns, info.st_mode)
            digest = file_sha(entry)
            after = entry.stat()
            if before != (after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns, after.st_mode):
                raise ValueError(f'build input changed while hashing {entry}')
            entries.append((name, 'file', info.st_mode & 0o111, digest))
        else:
            raise ValueError(f'unsupported build input at {entry}')

    walk(Path(path), '.', frozenset())
    return content_hash(entries)


def seal(inputs, staged):
    return {'schema': SCHEMA, 'inputs': inputs, 'staged': staged}


def verify(receipt, inputs, staged):
    if receipt != seal(inputs, staged):
        raise ValueError('build receipt does not match current inputs and staged bytes')


def verify_sites(workspace, sites):
    """Check each cited declaration's L1 hash against its staged file."""
    root = workspace.resolve(strict=True)
    hashes = {}
    for name, site in sites.items():
        relative = Path(site['file'])
        path = root / relative
        if relative.is_absolute() or '..' in relative.parts or not path.resolve().is_relative_to(root):
            raise ValueError(f'{name}: staged declaration path leaves the workspace: {relative}')
        if not path.is_file():
            raise ValueError(f'{name}: staged declaration file missing: {relative}')
        if path not in hashes:
            hashes[path] = file_sha(path)
        if hashes[path] != site['source_sha256']:
            raise ValueError(f'{name}: staged declaration differs from the L1 source hash: {relative}')
