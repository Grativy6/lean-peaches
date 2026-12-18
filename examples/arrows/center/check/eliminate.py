import sys
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter

from models import add,diff,k,neg,mul,div,O,I
def vrow(v):
    p=tuple(zip(v[:3],v[3:6]))
    return p,v[6],v[7]
def norm(v,w):
    p,a,b=v;q,c,d=w
    val=O
    for x,y in zip(p,q):val=add(val,mul(x,y))
    return [add(k(a,y),k(c,x)) for x,y in zip(p,q)]+[add(k(b,y),k(d,x)) for x,y in zip(p,q)]+[(a*d+b*c,0),(a*c+b*d,0),val]
def rowdiff(a,b):
    return [diff(x,y) for x,y in zip(a,b)]
def rref(rows,n=8):
    r=[list(row) for row in rows]
    piv={}
    for j in range(n):
        count=len(piv)
        i=next((i for i in range(count,len(r)) if r[i][j]!=O),None)
        if i is None:continue
        r[i],r[count]=r[count],r[i]
        x=div(I,r[count][j])
        r[count]=[mul(x,v) for v in r[count]]
        for l in range(len(r)):
            if l!=count and r[l][j]!=O:
                g=r[l][j]
                r[l]=[diff(x,mul(g,y)) for x,y in zip(r[l],r[count])]
        piv[j]=count
    if any(row[n]!=O for row in r[len(piv):]):return None
    free=[i for i in range(n) if i not in piv]
    return tuple(tuple(neg(r[piv[j]][i]) for i in free+[n]) if j in piv else tuple(I if j==i else O for i in free+[n]) for j in range(n))

def cases(src,inputs):
    byid={int(l.split()[0]):[int(v)for v in l.split()[1:]] for l in Path(src).read_text().splitlines()}
    for i,u,v,w in sorted({tuple(map(int,l.split()[:4])) for l in Path(inputs).read_text().splitlines()}):
        mat=[tuple(byid[i][8*j:8*j+8]) for j in range(8)]
        def vec(x):
            return vrow(tuple(sum((-1 if x>>j&1 else 1)*a for j,a in enumerate(col)) for col in zip(*mat)))
        A,B,C=map(vec,(u,v,w))
        rows=[rowdiff(norm(vrow(r),vrow(r)),[O]*7+[(16,0),O]) for r in mat[:6]]
        p=norm(A,A)
        rows+=[rowdiff(p,norm(B,B)),rowdiff(p,norm(C,C)),norm(A,B),norm(B,C),norm(C,A)]
        sol=rref(rows)
        yield (i,u,v,w),sol,p

def step_reduce(s):
    # X.X=R, Y.Y=R, X.Y=Z. Eliminate quadratic monomials first.
    n=len(s[0])
    pairs=[(j,l) for j in range(n-1) for l in range(j,n-1)]+[(j,n-1) for j in range(n)]
    rows=[]
    for a,b,c in [(0,0,7),(3,3,7),(0,3,6)]:
        def term(j,l):
            r=O
            for h in range(3):r=add(r,mul(s[h+a][j],s[h+b][l]))
            if l==n-1:r=diff(r,s[c][j])
            return r
        rows.append([add(term(j,l),term(l,j)) if j!=l else term(j,j) for j,l in pairs])
    # Gaussian elimination only among the quadratic coefficients
    i=0
    for j in range(len(pairs)-n):
        t=next((t for t in range(i,len(rows)) if rows[t][j]!=O),None)
        if t is None:continue
        rows[i],rows[t]=rows[t],rows[i]
        for l in range(i+1,len(rows)):
            if rows[l][j]==O: continue
            r=div(rows[l][j],rows[i][j])
            rows[l]=[diff(x,mul(r,y))for x,y in zip(rows[l],rows[i])]
        i+=1
    remaining=[line[-n:] for line in rows[i:]]
    if not remaining:return s
    z=rref(remaining,n-1)
    if z is None:return None
    def build(v):
        row=[O]*len(z[0])
        for x,arr in zip(v,z):
            row=[add(a,mul(x,y)) for a,y in zip(row,arr)]
        row[-1]=add(row[-1],v[-1])
        return tuple(row)
    return tuple(build(v) for v in s)

def exclude(s):
    i=0
    while s is not None:
        if len(s[0])==1:
            x=[v[0] for v in s]
            for a,b,c in [(0,0,7),(3,3,7),(0,3,6)]:
                val=O
                for j in range(3):val=add(val,mul(x[a+j],x[b+j]))
                if val!=x[c]:return i+1
            break
        t=step_reduce(s)
        if s==t:break
        s=t
        i+=1
    assert s is None,s
    return i

def main():
    tally=Counter()
    for k,s,p in cases(sys.argv[1],sys.argv[2]):
        tally[exclude(s)]+=1
    print('Contradictions by number of elimination rounds:',dict(tally))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use asserts')
    main()
