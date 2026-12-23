"""Test the one-break completion problem after preserving any three piles.

This is an independent numerical SAT calculation. It requires CaDiCaL on PATH
or its full path in the CADICAL environment variable. No third-party Python
modules or internet access are necessary. Every query allows free recoloring
of the two original mismatched pairs and all sites outside the chosen piles.
"""
from itertools import combinations
import os
import subprocess

# Hearthline Wick's Elsewhere coloring, modular permutation and 64 edits
# of Onur Eşer's S6-545.txt. Data copyright 2026 Onur Eşer, CC BY 4.0.
# https://github.com/Hephaestus-Zero/schur-545/blob/main/anc/S6-545.txt
# https://creativecommons.org/licenses/by/4.0/
word = '13050212220443513513523100245144304155352053351301532500541315005215225054434034414100512141503143445135235003321350453453001512510325345304344400252152050131430522521035135000231235054453453013223513513500025322003155300051252044341301541510025414430434430052352100213140004131200125325003443403441452001514510314344025215000355130022352300531531532231035435445003213200053153012522503413105025125200444340354352301521510035435405312330053253154434130514121500141443043445052251250051314500523510315335025355140344154200132531531534402221205031'
assert len(word) == 545 and set(word) == set('012345')
c = [-1] + list(map(int, word))
assert [i for i in range(1,273) if c[i] != c[546-i]] == [182,207]
assert all(c[i] != c[j] or c[i] != c[i+j]
           for i in range(1,273) for j in range(i,546-i))


def rep(i):
    """Fold all but 182 and 364. Use index 274 as an alias for 364."""
    return 274 if i == 364 else min(i,546-i)


def variable(i, color):
    return 6*(i-1)+color+1


constraints = {tuple(sorted({rep(i),rep(j),rep(i+j)}))
               for i in range(1,273) for j in range(i,546-i)}
assert min(map(len,constraints)) == 2
pairs = {t for t in constraints if len(t) == 2}
triples = {t for t in constraints
           if len(t) == 3 and not (set(combinations(t,2)) & pairs)}
assert len(pairs) == 273 and len(triples) == 24572
# At least one color per site suffices. If several were true, one could choose
# any of them at each unpinned site. The conflict clauses only forbid colors.
clauses = [[variable(i,k) for k in range(6)] for i in range(1,275)]
clauses += [[-variable(i,k) for i in t]
            for t in sorted(pairs | triples) for k in range(6)]
body = ''.join(' '.join(map(str,row)) + ' 0\n' for row in clauses)
solver = os.environ.get('CADICAL', 'cadical')
for cols in combinations(range(6),3):
    forced = [variable(i,c[i]) for i in range(1,274)
              if i not in (182,207) and c[i] in cols]
    data = f'p cnf 1644 {len(clauses)+len(forced)}\n' + body
    data += ''.join(f'{x} 0\n' for x in forced)
    test = subprocess.run([solver, '-q'], text=True, input=data,
                          stdout=subprocess.PIPE)
    if test.returncode != 20 or 's UNSATISFIABLE' not in test.stdout:
        raise RuntimeError(f'No UNSAT verdict for {cols}: {test.stdout}')
    print(cols, len(forced), 'fixed representatives, UNSAT', flush=True)
print('All 20 triples checked. A one-break coloring would have to change')
print('at least four original piles even ignoring 182, 364, 207 and 339.')
