"""Generate the four folded arrangements required by rational independence."""
import itertools as it
from collections import Counter
from math import lcm
from fractions import Fraction
import numpy as np
import options as o
from columns import dot,neg

def basis(ids):
    ss=o.w[list(ids)]
    # Use a rational inverse. Require all ten rows, including the unused ones.
    if len(o.piv(ss))!=6:return None
    d=o.D[o.base]
    h=np.linalg.solve(ss[:,o.base].T,d)
    den=lcm(*(Fraction(float(x)).limit_denominator(2048).denominator for x in h.ravel()))
    m=np.rint(den*h).astype(np.int64)
    assert den<=1000 and abs(m).max()<1000 and np.array_equal(ss.T@m,o.D*den)
    return m,den

def six():
    found=[]
    signs=np.asarray(list(it.product((1,-1),repeat=6)))
    count=0
    for ix in it.combinations(o.forms,6):
        data=basis(ix)
        if data is None:continue
        m,den=data
        count+=1
        # In the normalized D frame the squared icosahedron radius is 3-phi.
        hits=sum(dot(list(map(int,v)),list(map(int,v)))==(3*den**2,-den**2)
                 for v in signs@m)
        if hits>=12:found.append(ix)
    print('Six-column bases',count,'admitting the twelve required radii',len(found))
    assert count==494 and len(found)==1
    return found[0]

def cases():
    base=six()
    # Every independent six-subset must pass. Basis exchange excludes
    # any additional column not in the unique set, up to reversal.
    m,den=basis(base)
    assert den==2 and all(dot(tuple(map(int,x)),tuple(map(int,x)))==(2,1)for x in m)
    idx=np.array([[base.index(row[j]) for j in base] for row in o.syms])
    seen=set()
    for assignment in it.combinations_with_replacement(range(6),9):
        if assignment in seen or len(set(assignment))!=6:continue
        seen.update(map(tuple,np.sort(idx[:,assignment],axis=1)))
        pattern=tuple(base[t] for t in assignment)
        table=np.zeros((9,9),dtype=np.int64)
        f=0
        for i in range(6):
            fst=assignment.index(i)
            table[fst,:6]=m[i]
            for j in range(fst+1,fst+assignment.count(i)):
                table[fst,f+6]=-2
                table[j,f+6]=2
                f+=1
        assert np.array_equal(o.w[list(pattern)].T@table,np.c_[2*o.D,np.zeros((10,3),int)])
        yield pattern,table
    assert len(seen)==56

def group(m):
   # Permutations preserving every signed dot product within the six folded directions.
   # Equal columns of the D sign table are the pieces of an original arrow.
   t,a=m
   un=sorted(set(t))
   grouped=np.array([a[[i for i,v in enumerate(t) if v==j]].sum(0) for j in un])[:,:6]
   X=grouped[:,:3];Y=grouped[:,3:]
   gram=(X@X.T+Y@Y.T, X@Y.T+Y@X.T+Y@Y.T)
   ids=[tuple(j for j,v in enumerate(t) if v==z) for z in un]
   for p in it.permutations(range(6)):
       if any(len(ids[i])!=len(ids[p[i]]) for i in range(6)):continue
       signs=np.array([1 if gram[1][0,j]==gram[1][p[0],p[j]] else -1 for j in range(6)])
       if not all(np.array_equal(s,signs[:,None]*signs*s[np.ix_(p,p)])for s in gram):continue
       for seq in it.product(*[list(it.permutations(ids[p[j]])) for j in range(6)]):
            yield tuple(k for block in seq for k in block),sum(1<<i for i in range(9) if signs[un.index(t[i])]==-1)

def save4(path):
    records=list(cases())
    assert len(records)==4
    with open(path,'w') as f:
        for j,(t,m) in enumerate(records):
            reps=list(group((t,m)))
            assert abs(m).sum(axis=0).max()<=12
            print('Splits',sorted(Counter(t).values()),'symmetries',len(reps))
            print(j,*m.ravel(),len(reps),*(x for p,z in reps for x in (*p,z)),file=f)
