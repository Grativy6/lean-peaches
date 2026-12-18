import numpy as np
import columns
from itertools import product,combinations,combinations_with_replacement
from collections import Counter,defaultdict
from math import gcd
from pathlib import Path
D=np.array(columns.half,dtype=np.int64)
base=[0,1,2,4,5,6]
left=[3,7,8,9]
# Compute integer witnesses for the projection. Reject unless every identity holds exactly.
W=np.rint(20*(np.eye(10)-D@np.linalg.solve(D.T@D,D.T))).astype(np.int64)
assert not np.any(W@D) and np.array_equal(W@W,20*W) and np.trace(W)==80
assert np.array_equal(W.T,W)
def piv(T):
    a=T.tolist()
    rows=[]
    for j in range(len(a)):
        for k,p in rows:
            if a[j][k]:
                b=a[j][k]
                a[j]=[x*p[k]-b*y for x,y in zip(a[j],p)]
                d=gcd(*a[j])
                if d:a[j]=[x//d for x in a[j]]
        ix=next((i for i,t in enumerate(a[j]) if t),None)
        if ix is not None:rows.append((ix,a[j]))
    return [p[0] for p in rows]
assert len(piv(W[left]))==4 and len(piv(D[base]))==6
w=np.array([(1,)+f for f in product((1,-1),repeat=9)])
res=w@W[left].T
groups=defaultdict(list)
def norm(a):
 d=gcd(*map(int,a)); z=next((s for s in a if s),0)
 return tuple(int(q//(d if z>0 else -d)) for q in a) if d else (0,0,0,0)
for i,r in enumerate(res):
 groups[norm(r)].append(i)
forms=groups.pop((0,0,0,0))
def plane(a,b):
 return norm([a[i]*b[j]-a[j]*b[i] for i,j in combinations(range(4),2)])
planes=defaultdict(set)
for i,j in combinations(groups,2):
 p=plane(i,j);planes[p].update([i,j])
sx=columns.symmetries()
def perm(p):
 x=np.c_[w,-w][:,p[:10]]
 return (x[:,0,None]!=x[:,1:])@(2**np.arange(8,-1,-1))
syms=np.unique(np.array([perm(p) for p in sx]),axis=0)
keys=[norm(x) for x in res]
assert len(sx)==120 and len(syms)==60
assert all(sorted(t)==list(range(len(w))) for t in syms)
assert all(set(t[forms])==set(forms) for t in syms)
def planereps():
 pending=set(planes)
 for p,s in sorted(planes.items(),key=lambda e:-sum(len(groups[r]) for r in e[1])):
  if p not in pending:continue
  a,b=[groups[r][0] for r in sorted(s)[:2]]
  orbit={plane(keys[t[a]],keys[t[b]]) for t in syms}
  assert orbit<=pending
  for perm in syms:
   other=planes[plane(keys[perm[a]],keys[perm[b]])]
   assert {keys[perm[groups[t][0]]] for t in s}==other
  pending-=orbit
  yield sorted(forms+sum((groups[r] for r in sorted(s)),[])),len(orbit)
reps=list(planereps())

def rr():
 pending=set(groups)
 for k,g in sorted(groups.items(),key=lambda e:-len(e[1])):
    if k not in pending:continue
    orbit={keys[t[g[0]]] for t in syms}
    assert orbit<=pending
    for t in syms:assert sorted(t[g])==groups[keys[t[g[0]]]]
    pending-=orbit
    yield list(forms)+g,len(orbit)
R7=list(rr())
def colororbs():
 inv=[columns.half.index(p if p in columns.half else columns.neg(p)) for p in columns.D]
 perm=[tuple(inv[j] for j in p[:10]) for p in sx];known={0,1023}
 for b in range(1,1024):
    if b in known:continue
    ixs=[j for j in range(10) if b>>j&1]
    known.update(sum(1<<p[i] for i in ixs) for p in perm)
    yield ixs
def colors():
 for ix in colororbs():
    arr=np.zeros((2**(len(ix)-1),10),int)
    arr[:,ix]=np.array([(1,)+f for f in product((1,-1),repeat=len(ix)-1)])
    allrows=np.vstack((w,arr))
    new=defaultdict(list)
    for i,a in enumerate(arr):
        new[norm(W[left]@a)].append(i+512)
    aff=new.get((0,0,0,0),[])
    if aff:yield 6,allrows[list(forms)+aff],len(aff)
    for key,v in new.items():
        if not any(key):continue
        if len(v)+len(aff)<2:continue
        idx=list(forms)+groups.get(key,[])+aff+v
        yield 7,allrows[idx],len(v)+len(aff)
def write(f,i,S,k=0):
 idx=piv(S)
 assert len(idx) in (6,7,8)
 print(i,len(S),*S[:,idx].ravel(),*D[idx].ravel(),file=f)
 return idx
def save(path):
 path=Path(path)
 ext=list(colors())
 with open(path/'global.in','w') as f:
    for i in range(len(reps)-1,-1,-1):write(f,i,w[reps[i][0]])
 with open(path/'full7.in','w') as f:
    for i,(indices,_) in enumerate(R7):write(f,i,w[indices])
 with open(path/'color7.in','w') as f:
    for i,(n,A,sparse) in enumerate(ext):
        if n==7:
           print(sparse,end=' ',file=f)
           write(f,i+6,A)
 print('Signed planes',len(planes),len(reps),'signed lines',len(groups),len(R7),'sparse restrictions',len(ext))
if __name__=='__main__':
 import sys
 save(sys.argv[1])
