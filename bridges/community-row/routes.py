"""Render the two recorded paths. This only reads records. check.py also inspects Lean terms."""
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
UP = 'cd181234705059a5719c24808d66945e79a23cab'

def source(step):
    return step['module'].replace('.', '/') + '.lean'

def get_rows():
    data = json.loads((ROOT / 'checks/ordinary-rh.paths.json').read_text(encoding='utf-8'))
    the_row, = [r for r in data['paths'] if r['target'] == 'CleanPeaches.row_implication']
    a = the_row['path']
    b = json.loads((HERE / 'upstream-path.json').read_text(encoding='utf-8'))
    if b['revision'] != UP or b['edge'] != 'body':
        raise ValueError('community pin or edge type changed')
    b = b['path']
    if len(a) != 24 or len(b) != 24 or a[0]['declaration'] != 'CleanPeaches.riemannHypothesis' or \
       b[0]['declaration'] != 'riemannHypothesis' or a[-1]['declaration'] != 'CleanPeaches.row_implication' or \
       not b[-1]['declaration'].endswith('.flatChart_hyperbolicGram_add_shift_mem_coordinateBox_iff'):
        raise ValueError('route changed, inspect before publishing')
    for s in a:
        if not (ROOT / source(s)).is_file():
            raise FileNotFoundError(source(s))
    return list(zip(a, b))

def render():
    rows = get_rows()
    same = sum(a['declaration'] == b['declaration'] for a,b in rows)
    body = [
        '# Two paths of 23 steps',
        '',
        '[Start with the row](README.md) · [What was checked](MAP.md) · [Hidden uses](HIDDEN.md)',
        '',
        'Read each column **down**. Each step takes one reference in a stored declaration body. '
        'The arrows run from a result to something it uses. Read upward to see what relies on a lemma. '
        'Row numbers count hops from the respective root. They do not measure proof difficulty.',
        '',
        f'The two columns have the same length and {same} matching declaration names at the same positions. '
        'A shared name is a place to compare the sources. It cannot certify equal types or proofs across revisions. '
        'There is no proof arrow across a row of this table.',
        '',
        '| Step | Lean PEACHES · ordinary RH | Readable community edition · RH |',
        '| ---: | --- | --- |',
    ]
    for j,(a,b) in enumerate(rows):
        left = a['declaration'].rsplit('.',1)[-1]
        right = b['declaration'].rsplit('.',1)[-1]
        body.append(f'| {j} | [`{left}`](../../{source(a)}) | '
                    f'[`{right}`](https://github.com/leanprover-community/riemann-hypothesis/blob/{UP}/src/{source(b)}#L{b["line"]}) |')
    body.extend(['','**Three turns to notice**','',
        '* Step 1 takes the PEACHES prime-class route on the left and the community GRH route on the right.',
        '* Step 5 uses the main inequality on each side. Compare the source versions before moving between them.',
        '* Step 23 reaches two different destinations. The left ends at the forward row theorem. The right ends at the original box equivalence. Only the separate test in [check.py](check.py) inserts an actual call between the two developments.',
        '',
        '[Saved left path](../../checks/ordinary-rh.paths.json) · [Saved right path](upstream-path.json) · [Bridge receipt](result.txt)',
        '', 'Regenerate with `python3 routes.py --write`. Running without a flag checks for drift.'])
    return '\n'.join(body)+'\n'

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args = p.parse_args()
    dest = HERE / 'ROUTES.md'
    output = render()
    if args.write:
        dest.write_text(output,encoding='utf-8',newline='\n')
    if not dest.is_file() or dest.read_text(encoding='utf-8') != output:
        raise SystemExit('ROUTES.md differs from the two input records')
    print('PASS two route records, 24 named nodes each, all PEACHES module targets exist')
