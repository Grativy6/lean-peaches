"""Numerical obstruction to local one-break repair, with python-sat 1.9.dev27.

Run python3 Radius.py 15. A cost >= 15 rules out recoloring at most fourteen
of the 271 representatives outside the two exceptional pairs. This is a
solver calculation, not a Lean proof. We let both exceptional pairs change
for free and require that only 182,364 disagree in the result.

The baseline adapts Onur Eşer's S6-545.txt, copyright (c) 2026 Onur Eşer,
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
https://github.com/Hephaestus-Zero/schur-545/blob/main/anc/S6-545.txt
Hearthline Wick reordered positions using multiplier 373 modulo 546,
then changed 64 sites.
"""
from itertools import combinations
import sys
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

base = "x13050212220443513513523100245144304155352053351301532500541315005215225054434034414100512141503143445135235003321350453453001512510325345304344400252152050131430522521035135000231235054453453013223513513500025322003155300051252044341301541510025414430434430052352100213140004131200125325003443403441452001514510314344025215000355130022352300531531532231035435445003213200053153012522503413105025125200444340354352301521510035435405312330053253154434130514121500141443043445052251250051314500523510315335025355140344154200132531531534402221205031"
assert len(base) == 546
assert all(not base[i] == base[j] == base[i+j] for i in range(1,273) for j in range(i,546-i))
assert [i for i in range(1,273) if base[i] != base[546-i]] == [182,207]

def rep(i):
    return 274 if i == 364 else min(i,546-i)

def atom(i,c):
    return 6*i+c

# Every sum triple collapses to a set of two or three representatives.
# A forbidden three-way equality is redundant when a two-way one subsumes it.
triples = {tuple(sorted({rep(i),rep(j),rep(i+j)})) for i in range(1,273) for j in range(i,546-i)}
assert not any(len(t) < 2 for t in triples)
pairs = {t for t in triples if len(t)==2}
edges = sorted(t for t in triples if len(t)==2 or not any(e in pairs for e in combinations(t,2)))
# Sort the colors at the free endpoints. Equivalent since the two representatives
# have interchangeable roles in all constraints and contribute zero to cost.
assert set(edges) == {tuple(sorted(274 if i==182 else 182 if i==274 else i for i in t)) for t in edges}
def colors(i):
    return range(5) if i==182 else range(1,6) if i==274 else range(6)

cnf = WCNF()
for i in range(1,275):
    cnf.append([atom(i,c) for c in colors(i)])
    for c,d in combinations(colors(i),2):
        cnf.append([-atom(i,c),-atom(i,d)])
for t in edges:
    for c in range(6):
        if all(c in colors(i) for i in t):
            cnf.append([-atom(i,c) for i in t])
for a in colors(182):
    for b in colors(274):
        if a>b:
            cnf.append([-atom(182,a),-atom(274,b)])
for i in range(1,274):
    if i not in (182,207):
        cnf.append([atom(i,int(base[i]))],weight=1)

target = int(sys.argv[1]) if len(sys.argv)>1 else 15
class LowerBound(RC2):
    def process_core(self):
        super().process_core()
        print('Certified by solver to cost at least', self.cost, flush=True)
        if self.cost >= target:
            raise StopIteration

with LowerBound(cnf,solver='cadical195',adapt=True,trim=3,minz=False,verbose=0) as opt:
    try:
        model = opt.compute()
    except StopIteration:
        print('Target lower bound reached.')
    else:
        if model is None:
            print('No solution.')
        else:
            print('Optimum', opt.cost)
            print(''.join(str(next(c for c in colors(rep(i)) if atom(rep(i),c) in model)) for i in range(1,546)))
