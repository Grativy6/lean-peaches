"""Generate all A=B and B=C statements and check each real Lean report."""
from pathlib import Path
import argparse
import itertools
import json
import os
import shutil
import subprocess
import tempfile

from evidence import HERE, NAMES, AXES, dependencies, lookup


def build_triples(root):
    commands = ['import Cube', 'namespace Triple']
    items = []
    for x, y, z in itertools.product(range(8), repeat=3):
        name = f'compare_{x:03b}_{y:03b}_{z:03b}'
        a, b, c = (NAMES[i] for i in (x, y, z))
        source = f'theorem {name} : Cube.{a} = Cube.{b} ∧ Cube.{b} = Cube.{c} := ⟨rfl, rfl⟩'
        commands.extend((source, '#print axioms ' + name))
        items.append((name, source, (x, y, z)))
    commands.append('end Triple')
    (root/'Triples.lean').write_text('\n'.join(commands)+'\n', encoding='utf8')
    return items


def verify(root):
    def run(*args):
        result = subprocess.run(['lean', '-DwarningAsError=true', *args], cwd=root,
                                env=dict(os.environ, LEAN_PATH=str(root)), text=True,
                                encoding='utf8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout[-1800:])
        return result.stdout

    shutil.copyfile(HERE/'Cube.lean', root/'Cube.lean')
    version = run('--version').split('version ')[1].split(',')[0]
    assert (HERE.parents[1]/'lean-toolchain').read_text().strip().endswith(':v'+version)
    corners = run('-o', 'Cube.olean', 'Cube.lean')
    masks = [dependencies(lookup(corners, 'Cube.'+n)) for n in NAMES]
    for i, mask in enumerate(masks):
        assert mask == {a for a, bit in zip(AXES, f'{i:03b}') if bit == '1'}
    items = build_triples(root)
    output = run('Triples.lean')
    counts = [0]*8
    rows = []
    for name, code, (x, y, z) in items:
        report = lookup(output, 'Triple.'+name)
        observed = dependencies(report)
        assert observed == masks[x] | masks[y] | masks[z], report
        mask = masks.index(observed)
        counts[mask] += 1
        rows.append([code, report, mask])
    assert counts == [1,7,7,49,7,49,49,343]
    print('All 512 dependency sets matched. Counts in binary order', counts)
    cube = (root/'Cube.lean').read_text(encoding='utf8').split('#print axioms')[0]+'end Cube\n'
    return dict(lean=version, names=NAMES, rows=rows, cube=cube)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='refresh the recorded comparisons')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='triple-cube-') as folder:
        data = verify(Path(folder))
    page = HERE / 'triples.html'
    text = page.read_text(encoding='utf8')
    start = '<script type="application/json" id="triples">'
    assert text.count(start) == 1
    left, rest = text.split(start)
    old, right = rest.split('</script>', 1)
    payload = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('<', r'\u003c')
    payload = payload.replace('],["theorem ', '],\n["theorem ')
    if args.write:
        page.write_text(left+start+'\n'+payload+'\n</script>'+right, encoding='utf8', newline='\n')
    elif old.strip() != payload:
        raise SystemExit('The page differs from the current Lean output.')
    print('Triples verified on Lean',data['lean'])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Keep Python assertions on.')
    main()
