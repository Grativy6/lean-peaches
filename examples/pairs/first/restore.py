"""Rebuild and check one or all of the Gen 1 proof kits from this checkout."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]


def inside(base, name):
    dest = (base / name).resolve()
    if Path(name).is_absolute() or '..' in Path(name).parts or base not in dest.parents:
        raise ValueError(name)
    return dest


def materialize(kit, out):
    target = out / kit.name
    shutil.copytree(kit, target)
    driver = out / 'verify.py'
    shutil.copyfile(kit.parent / 'verify.py', driver)
    imports = json.loads((kit / 'imports.json').read_bytes())
    for local, (source, digest) in imports.items():
        src = inside(REPO, source)
        dest = inside(target, local)
        data = src.read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f'Import mismatch in {kit.name}: {local}')
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open('xb') as f:
            f.write(data)
    return driver


def run(kit, prove):
    with tempfile.TemporaryDirectory(prefix='pear-') as scratch:
        parent = Path(scratch).resolve()
        driver = materialize(kit, parent)
        base = [sys.executable, '-B', str(driver), kit.name]
        if not prove:
            subprocess.run(base + ['--only', 'contract'], cwd=parent, check=True)
            return
        # The mathematical proof run is independent of each room's original UI tests.
        for language in ('lean', 'rocq'):
            args = base + ['--only', language, '--mutate']
            if (kit/'recipe.json').exists() and language == 'lean':
                args.append('--dual')
            subprocess.run(args, cwd=parent, check=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('name', nargs='?', help='Kit folder name. Defaults to all.')
    ap.add_argument('--prove', action='store_true', help='Also run both proof toolchains.')
    args = ap.parse_args()
    kits = sorted([f.parent for glob in ('*/recipe.json', 'room-b/*/basket.json')
                   for f in HERE.glob(glob)])
    if len(kits) != 126 or len(set(k.name for k in kits)) != len(kits):
        raise ValueError('Missing or ambiguous kit')
    selected = [k for k in kits if args.name is None or k.name == args.name]
    if not selected:
        ap.error('Unknown kit. Follow the kit name on a numbered basket.')
    for k in selected:
        run(k, args.prove)
    print('PASS', len(selected), 'restored kits and', 'proof replays' if args.prove else 'statement checks')


if __name__ == '__main__':
    main()
