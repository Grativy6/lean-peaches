"""Reproduce the entry, forced colors and 446-site marker set without dependencies."""
from pathlib import Path
import re
p=Path(__file__).resolve().parent
s=(p/'Base.lean').read_text()
v=[-1]+list(map(int,(p/'entry.txt').read_text().strip()))
assert len(v)==546 and set(v[1:])==set(range(6))
def num(name):
    return int(re.search('def '+name+r' : Nat := (0x[0-9a-f]+)',s).group(1),16)
assert num('packed')==sum(v[i]<<(3*i) for i in range(1,546))
triples=[(x,y,x+y) for x in range(1,273) for y in range(x,546-x)]
assert len(triples)==74256
assert not any(v[x]==v[y]==v[z] for x,y,z in triples)
assert [i for i in range(1,273) if v[i]!=v[546-i]]==[182,207]
r=[v[min(i,546-i)] for i in range(546)]
r[182]=r[364]=None
assert not any(r[x]!=None and r[x]==r[y]==r[z] for x,y,z in triples)
bad={}
for gap in (182,364):
    for i in range(1,546-gap):
        if r[i]!=None and r[i]==r[i+gap]:
            bad.setdefault(r[i],(i,i+gap))
print('Exclusions from repeated colors',bad)
assert set(range(6))-bad.keys()=={5}
ans=[]
for a in range(6):
    for b in range(6):
        if a==b:continue
        r[182],r[364]=a,b
        if not any(r[x]==r[y]==r[z] for x,y,z in triples):
            ans.append((a,b))
assert not ans
print('No two distinct colors fill the holes.')
# Peel away positions until each surviving site has a witness against
# each of its other colors. The stronger 5-step claim is proved in Lean.
S=set(range(1,546))
while True:
    blocked=[set() for _ in range(546)]
    for x,y,z in triples:
        if x in S and y in S and z in S:
            if v[x]==v[y]:blocked[z].add(v[x])
            if v[x]==v[z]:blocked[y].add(v[x])
            if v[y]==v[z]:blocked[x].add(v[y])
            if x==y:blocked[x].add(v[z])
    U={i for i in S if len(blocked[i])==5}
    if U==S:break
    S=U
assert len(S)==446
assert num('locked')==sum(1<<i for i in S)
assert {25,207,364}<=S
print('All 74,256 sums, the two breaks, both masks and all 446 sites agree.')
