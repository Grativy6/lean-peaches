"""All assignments to the twenty vertices whose centered bit columns
have rank seven. Python 3.11+, no packages or network."""
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
from math import gcd, comb, lcm
from collections import Counter,defaultdict
import sys

def rotate(v,i):
    return v[-i:]+v[:-i]
def neg(v):
    return tuple(-x for x in v)
def dot(a,b):
    x,y,z,u,v,w=a
    p,q,r,g,h,l=b
    t=u*g+v*h+w*l
    return (x*p+y*q+z*r+t,x*g+y*h+z*l+u*p+v*q+w*r+t)
def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))
S=(1,-1)
cube=[s+(0,0,0) for s in product(S,repeat=3)]
rect=[rotate((0,-a,0),j)+rotate((0,a,b),j) for j in range(3) for a,b in product(S,repeat=2)]
half=[p for p in cube+rect if next(x for x in p if x)>0]
D=half+[neg(p) for p in half]
anchors=(0,1,2,4,5,6)
base=19
assert len(set(D))==20
vec=[diff(p,D[base]) for p in D]
rest=tuple(i for i in range(base) if i not in anchors)

def inverse(mat):
    n=len(mat)
    r=[[Q(x) for x in row]+[Q(i==j) for j in range(n)] for i,row in enumerate(mat)]
    for i in range(n):
        j=next(j for j in range(i,n) if r[j][i])
        r[j],r[i]=r[i],r[j]
        r[i]=[x/r[i][i] for x in r[i]]
        for j in range(n):
            if i!=j and r[j][i]:
                r[j]=[x-r[j][i]*y for x,y in zip(r[j],r[i])]
    return [row[n:] for row in r]

def assignment_classes():
    # Prediction from six bits by linear interpolation of rational coordinates.
    m=inverse([vec[i] for i in anchors])
    q=[[sum(a*b for a,b in zip(vec[i],c)) for c in zip(*m)] for i in rest]
    scale=lcm(*(x.denominator for row in q for x in row))
    pred=[[int(x*scale) for x in row] for row in q]
    for i,row in zip(rest,pred):
        for h in range(6):
            assert sum(x*vec[j][h] for j,x in zip(anchors,row))==scale*vec[i][h]
    groups={}
    tails=[(sum((1<<i)*v for v,i in zip(t,rest)),[x*scale for x in t]) for t in product((0,1),repeat=13)]
    for b in product((0,1),repeat=6):
        fixed=sum((1<<i)*v for v,i in zip(b,anchors))
        expected=[sum(x*y for x,y in zip(b,row)) for row in pred]
        for low,t in tails:
            delta=tuple(a-c for a,c in zip(t,expected))
            factor=gcd(*delta)
            if factor:
                if next(x for x in delta if x)<0:factor=-factor
                delta=tuple(x//factor for x in delta)
            groups.setdefault(delta,[]).append(fixed|low)
    assert sum(map(len,groups.values()))==2**19
    affine=groups.pop((0,)*13)
    assert len(affine)==13 and 0 in affine
    affine.remove(0)
    blocks=[sorted(g) for g in groups.values() if len(g)>1]
    print('All classes including singleton outside directions:',len(groups),
          'multiword classes:',len(blocks),'nonconstant affine columns:',len(affine))
    return sorted(affine),blocks

def symmetries():
    G=[[dot(a,b) for a in D] for b in D]
    def visit(P):
        j=len(P)
        if j==20:
            yield P
            return
        for x in range(20):
            if x in P:continue
            if all(G[j][k]==G[x][v] for k,v in enumerate(P)):
                yield from visit(P+(x,))
    return list(visit(()))

def relabel(word,perm):
    code=sum(((word>>v)&1)<<i for i,v in enumerate(perm))
    return code^((1<<20)-1) if code>>19 else code

def representatives(affine,blocks):
    sym=symmetries()
    lookup={w:i for i,g in enumerate(blocks) for w in g}
    for p in sym:
        assert sorted(relabel(w,p) for w in affine)==affine
    pending=set(range(len(blocks)))
    for i,g in enumerate(blocks):
        if i not in pending:continue
        orbit=set()
        for p in sym:
            j=lookup[relabel(g[0],p)]
            assert sorted(relabel(w,p) for w in g)==blocks[j]
            orbit.add(j)
        assert orbit<=pending
        pending-=orbit
        yield g,len(orbit)
    assert not pending

def projection(g):
    a=g[0]
    for j in rest:
        h=[vec[i]+((a>>i)&1,) for i in (*anchors,j)]
        try:
            inverse(h)
            return (*anchors,j)
        except StopIteration:
            pass
    raise ValueError('No independent last row')

def generate(path):
    aff,blocks=assignment_classes()
    types=list(representatives(aff,blocks))
    print('Orbits:',len(types),'size histogram:',sorted(Counter(len(g) for g,_ in types).items()))
    count=0
    with open(path,'x',encoding='ascii') as f:
        for g,mult in types:
            dims=projection(g)
            rows=[sum(((word>>i)&1)<<k for k,i in enumerate(dims)) for word in g+aff]
            assert len(rows)==len(set(rows)) and 0 not in rows
            count+=comb(len(rows),7)-comb(12,7)-len(g)*comb(12,6)
            print(len(g),mult,*rows,*(x for i in dims for x in vec[i]),file=f)
    print('Seven-column selections to test:',count)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O')
    generate(sys.argv[1])
