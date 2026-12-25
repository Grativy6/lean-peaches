"""Recompile the original source in a clean directory and check one export twice."""
import argparse
from hashlib import sha256
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

CHECKS = Path(__file__).resolve().parent
ORIGINAL = CHECKS.parent / 'original'


def check(folder, module, theorems, dual):
    def run(*cmd, output=None):
        p = subprocess.run(cmd, cwd=folder, env=dict(os.environ, LEAN_PATH=str(folder)),
                           stdout=output or subprocess.PIPE, stderr=subprocess.PIPE)
        text = (p.stdout or b'').decode()
        if p.returncode or p.stderr or 'sorryAx' in text:
            raise RuntimeError(f'{cmd[0]} failed\n{text[-2000:]}\n{p.stderr.decode()[-2000:]}')
        return text

    src = ORIGINAL / (module + '.lean')
    shutil.copyfile(src, folder / src.name)
    print(run('lean', '--version').strip())
    print('Source SHA-256', sha256(src.read_bytes()).hexdigest())
    args = ['lean', '-j1', '-DwarningAsError=true', '-o']
    notes = run(*args, module + '.olean', src.name)
    if notes.strip():
        print(notes.strip())
    print(f'Compiled {src.name} with warnings as errors.')
    audit = f'import {module}\n' + ''.join(f'#print axioms {thm}\n' for thm in theorems)
    (folder / 'Recheck.lean').write_text(audit)
    report = run(*args, 'Recheck.olean', 'Recheck.lean')
    for name in theorems:
        if f"'{name}'" not in report:
            raise RuntimeError('No axiom report for ' + name)
    print(report.strip())
    if not dual:
        return
    target = folder / 'export.ndjson'
    with target.open('wb') as f:
        run('leanexport', 'Recheck', '--', *theorems, output=f)
    fingerprint = sha256(target.read_bytes()).hexdigest()
    print('Export SHA-256', fingerprint, flush=True)
    first = run('leanchecker', '--from-export', target.name)
    if 'Lean default kernel accepts' not in first:
        raise RuntimeError('Unexpected kernel output')
    print(first.strip(), flush=True)
    second = run('lean4lean', '-v', '--import', target.name)
    added = {line.split('adding thmDecl ', 1)[1].split()[0]
             for line in second.splitlines() if 'adding thmDecl ' in line}
    missing = set(theorems) - added
    if missing or fingerprint != sha256(target.read_bytes()).hexdigest():
        raise RuntimeError(f'Second checker mismatch. Missing {missing}.')
    print(f'lean4lean accepted the same export, including all {len(theorems)} specified statements.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dual', action='store_true', help='Also use leanexport, leanchecker and lean4lean.')
    options = parser.parse_args()
    module, *names = (CHECKS / 'statements.txt').read_text().strip().splitlines()
    assert names and len(set(names)) == len(names)
    with tempfile.TemporaryDirectory() as temporary:
        check(Path(temporary), module, names, options.dual)
