"""Rank-six binary encodings of a regular dodecahedron. Exact arithmetic.
A point stores xyz coefficients of 1 followed by xyz coefficients of phi.
The final component of each displayed matrix row is its right hand side.
"""
from itertools import combinations, product
from math import gcd
from fractions import Fraction as Q
from collections import Counter
from columns import inverse,dot,neg,diff,D

O=(0,0)
I=(1,0)
V=(0,)*6

def add(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))
def k(n,a):
    return tuple(n*x for x in a)
def mul(a,b):
    return (a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0]+a[1]*b[1])
def div(a,b):
    den=b[0]*b[0]+b[0]*b[1]-b[1]*b[1]
    c=mul(a,(b[0]+b[1],-b[1]))
    return (Q(c[0],den), Q(c[1],den))
def length(a):
    return dot(a,a)
def absolute(a):
    return a if next((x for x in a if x),0)>=0 else neg(a)
def normalized(m):
    d=gcd(*(x for row in m for x in row))
    assert d
    return tuple(sorted(tuple(x//d for x in absolute(row)) for row in m))
def linear(f,v):
    return sum(a*b for a,b in zip(f,v,strict=True))
def forms():
    arr=[]
    for x in [(1,0,0),(0,1,0),(0,0,1)]:
        for y in product((-1,0,1),repeat=3):
            f=x+y
            if all(abs(linear(f,v))==1 for v in D):
                arr.append(f)
    assert len(arr)==12
    return arr

def coords(f):
    # Columns of 4 F^-1. Scaling the entire picture by four is harmless.
    try:inv=inverse(f)
    except StopIteration:return None
    m=tuple(tuple(int(4*x) for x in col) for col in zip(*inv))
    assert all(linear(f[i],m[j])==4*(i==j) for i in range(6) for j in range(6))
    return m

def solve(matrix):
    """Eliminate over Q(phi). A rank-deficient consistent system stops the check."""
    m=[list(row) for row in matrix]
    q=0
    for j in range(4):
        i=next((i for i in range(q,6) if m[i][j]!=O),None)
        if i is None:continue
        m[q],m[i]=m[i],m[q]
        m[q]=[div(x,m[q][j]) for x in m[q]]
        for i in range(6):
            if i!=q and m[i][j]!=O:
                m[i]=[diff(x,mul(m[i][j],y)) for x,y in zip(m[i],m[q])]
        q+=1
    if any(not any(x!=O for x in row[:4]) and row[4]!=O for row in m):
        return 'inconsistent'
    assert q==4
    x=[m[i][4] for i in range(4)]
    assert all(row[-1]==add(add(mul(row[0],x[0]),mul(row[1],x[1])),
                             add(mul(row[2],x[2]),mul(row[3],x[3]))) for row in matrix)
    norm=add(add(mul(x[0],x[0]),mul(x[1],x[1])),mul(x[2],x[2]))
    assert norm!=x[3],x
    return 'norm mismatch'

def distinct(rows,bases):
    outcomes=Counter()
    for S in combinations(range(12),7):
        for i in S:
            order=tuple(j for j in S if j!=i)
            if order in bases:break
        else:
            outcomes['rank below six']+=1
            continue
        m=bases[order]
        # row i = sum (h_j/4) row j. The columns become m_j-(h_j/4)t.
        h=[linear(rows[i],v) for v in m]
        assert all(4*rows[i][a]==sum(h[j]*rows[order[j]][a] for j in range(6))
                   for a in range(6))
        eqs=[]
        for v,d in zip(m,h):
            eqs.append([k(8*d,(v[b],v[3+b])) for b in range(3)]
                       +[(16-d*d,0),k(16,length(v))])
        outcomes[solve(eqs)]+=1
    return outcomes

def equivalent(a,b,marked):
    # A signed permutation preserving the Gram matrix. For a split the
    # last (marked) vector must map to the last, allowing either sign.
    def go(ix,left,chosen):
        if not left:return True
        for j in left:
            if marked and (ix==5)!=(j==5):continue
            if length(a[ix])!=length(b[j]):continue
            for x in (b[j],neg(b[j])):
                if all(dot(a[ix],a[l])==dot(x,y) for l,y in enumerate(chosen)):
                    if go(ix+1,left-{j},chosen+[x]):return True
        return False
    return go(0,set(range(6)),[])

def families():
    rows=forms()
    bases={ix:m for ix in combinations(range(12),6)
           if (m:=coords([rows[j] for j in ix])) is not None}
    print('Independent affine bases',len(bases))
    print('Seven distinct affine patterns:',dict(distinct(rows,bases)))
    clusters=[]
    for m in bases.values():
        for j in range(-1,6):
            marked=j>=0
            fixed=m if not marked else m[:j]+m[j+1:]
            if len(set(map(length,fixed)))!=1:continue
            a=m if not marked else fixed+(m[j],)
            for c in clusters:
                if c[0]==marked and equivalent(a,c[1],marked):
                    c[2]+=1
                    break
            else:clusters.append([marked,a,1])
    print('Constant or repeated pattern:',sum(v for _,m,v in clusters),'cases in',len(clusters),'groups')
    return clusters

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O')
    for i,(marked,m,n) in enumerate(families()):
        print(i,'split' if marked else 'extra',n,length(m[0]),length(m[-1]))
