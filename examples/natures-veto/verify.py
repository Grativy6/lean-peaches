"""Check Nature’s Veto or its optional link to Council in a fresh directory. Python 3.10+, standard library."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FLAGS = ('lean', '-j1', '-DwarningAsError=true')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

# Ask Lean for the module and source position of each public theorem.
# Compiler-generated equations without a declaration range are excluded.
CATALOG = """
open Lean
run_cmd do
  let env ← getEnv
  for m in [MODULES] do
    let some i := env.getModuleIdx? m | throwError "missing module"
    for decl in env.header.moduleData[i.toNat]!.constants do
      let .thmInfo thm := decl | continue
      if isPrivateName thm.name then continue
      let some r ← findDeclarationRanges? thm.name | continue
      IO.println s!"{m} {r.selectionRange.pos.line} {thm.name}"
"""


def run(root, *cmd, output=None):
    p = subprocess.run(cmd, cwd=root, env=dict(os.environ, LEAN_PATH=str(root)),
                       stdout=output or subprocess.PIPE, stderr=subprocess.PIPE)
    text = (p.stdout or b'').decode('utf-8')
    if p.returncode or p.stderr or 'sorryAx' in text:
        raise RuntimeError(f"{cmd[0]} failed\n{text[-1800:]}\n{p.stderr.decode()[-1000:]}")
    return text


def check_export(root, names):
    target = root / 'proof.ndjson'
    with target.open('wb') as stream:
        run(root, 'leanexport', 'DeadlineAudit', '--', *names, output=stream)
    digest = sha256(target.read_bytes()).hexdigest()
    print('Shared export SHA-256', digest, flush=True)
    first = run(root, 'leanchecker', '--from-export', target.name)
    if 'Lean default kernel accepts' not in first:
        raise RuntimeError('Unexpected kernel output')
    print(first.strip(), flush=True)
    second = run(root, 'lean4lean', '-v', '--import', target.name)
    seen = {s.split('adding thmDecl ', 1)[1].split()[0]
            for s in second.splitlines() if 'adding thmDecl ' in s}
    missing = set(names) - seen
    if missing or digest != sha256(target.read_bytes()).hexdigest():
        raise RuntimeError(f'Second reader mismatch. Missing {sorted(missing)}')
    print(f'lean4lean accepted the same export including all {len(names)} named theorems.')


def verify(root, dual, earlier):
    pin = root / 'lean-toolchain'
    shutil.copyfile(HERE / pin.name, pin)
    version = run(root, 'lean', '--version').strip()
    print(version, flush=True)
    expected = pin.read_text().strip().removeprefix('leanprover/lean4:v')
    if not version.startswith(f'Lean (version {expected},'):
        raise RuntimeError('Use the supplied lean-toolchain.')
    parts = {}
    sources = [HERE / 'NaturesVeto.lean']
    if earlier is not None:
        if sha256(earlier.read_bytes()).hexdigest() != '75e7e91d24cb8f77354782a6bba07bd134fcda2bf98eb480b7a0d208e0d0c63d':
            raise RuntimeError('Supply the original Council.lean from Who Gets the Veto?')
        sources.extend([earlier, HERE / 'bridge' / 'CouncilBridge.lean'])
    for src in sources:
        path = root / ('Council.lean' if src == earlier else src.name)
        shutil.copyfile(src, path)
        if src == sources[-1]:
            parts[path.stem] = []
        print(path.name, 'SHA-256', sha256(path.read_bytes()).hexdigest(), flush=True)
        run(root, *FLAGS, '-o', path.stem + '.olean', path.name)
    if not parts or {'DeadlineAudit', 'DeadlineInventory'} & parts.keys():
        raise RuntimeError('Missing sources or reserved module name')
    imports = ''.join(f'import {m}\n' for m in parts)
    catalog = CATALOG.replace('MODULES', ', '.join('`' + m for m in parts))
    (root / 'DeadlineInventory.lean').write_text('import Lean\n' + imports + catalog, encoding='utf-8')
    for line in run(root, *FLAGS, 'DeadlineInventory.lean').splitlines():
        module, number, name = line.split(maxsplit=2)
        parts[module].append((int(number), name))
    names = [name for items in parts.values() for _, name in sorted(items)]
    if not names or len(set(names)) != len(names):
        raise RuntimeError('Empty or duplicate theorem inventory')
    audit = imports + ''.join(f'#print axioms {n}\n' for n in names)
    (root / 'DeadlineAudit.lean').write_text(audit, encoding='utf-8')
    report = run(root, *FLAGS, '-o', 'DeadlineAudit.olean', 'DeadlineAudit.lean')
    seen = set()
    for line in report.splitlines():
        match = re.fullmatch(
            r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        if not match or match[1] in seen or (match[2] and set(match[2].split(', ')) - ALLOWED):
            raise RuntimeError('Unexpected axiom report: ' + line)
        seen.add(match[1])
    if seen != set(names):
        raise RuntimeError('Axiom report and theorem inventory disagree')
    print(f'Compiled and imported {len(sources)} Lean module(s) with warnings as errors.')
    print(f'Checked {len(names)} named public theorems.')
    for module, items in parts.items():
        print(f'\n{module}.lean  {len(items)} named public theorems')
        for number, name in sorted(items):
            print(f'{number:4}  {name}')
    print('\n#print axioms')
    print(report.strip(), flush=True)
    if dual:
        check_export(root, names)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dual', action='store_true', help='Run leanexport, leanchecker and lean4lean.')
    parser.add_argument('--council', type=Path, help='Check only the two bridge theorems against an earlier Council.lean.')
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        verify(Path(tmp), options.dual, options.council)
