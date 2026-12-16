"""Independent finite check of five measurement rules on actual Pascal rows.
The Lean theorem handles rows and inputs beyond these finite controls."""
from math import comb, gcd, isqrt
from itertools import combinations
from functools import lru_cache

def prime(v):
    return v>1 and all(v%d for d in range(2,isqrt(v)+1))

def nxt(s):
    while True:
        s+=1
        if prime(s):return s

@lru_cache(None)
def maxp(x):
    """Largest prime divisor, returning zero for one."""
    if x==1: return 0
    a=x
    for p in range(2,isqrt(x)+1):
        while a%p==0:
            a//=p
            if a==1:return p
    return a

def runs(stop):
    t=1
    while t<=stop:
        p=nxt(t);r=min(t+p-2,nxt(p)-1)
        yield t,r
        t=r+1

def choose(s,m):
    if m>=1 and 7<=s<=12:return 12
    if m>=2 and 13<=s<=18:return 18
    if m>=3 and 19<=s:return 28
    i=nxt(s)-1
    return 6 if i==4 else i

def tag(i,m):
    return i if i in (12,18,28)[:m] else 0

def decode(t,r):
    if t==0:return 5 if r==1 else maxp(r)
    return maxp(r) if maxp(r)>t else {12:11,18:17,28:23}[t]

def pilot():
    blocks=list(runs(23))
    assert blocks==[(1,1),(2,3),(4,6),(7,12),(13,18),(19,28)]
    tally=0
    # Compute all reported gcds from the actual binomial coefficients.
    for s in range(1,24):
        for p in range(s+1,100):
            if not prime(p):continue
            n=p+s-1
            row=[comb(n,k)for k in range(n+1)]
            for u in range(1,300):
                g=p*u
                if gcd(g,row[s-1])!=1:continue
                tally+=1
                assert gcd(g,row[s])==p
                assert maxp(gcd(g,row[n//2]))==p
                assert maxp(gcd(g,row[nxt(s)-1]))==p
                for m in range(4):
                    i=choose(s,m)
                    assert 0<i<n and decode(tag(i,m),gcd(g,row[i]))==p
                i=next(end for a,end in blocks if a<=s<=end)
                r=gcd(g,row[i])
                if i<=3: d=3 if r==1 else maxp(r)
                else:d=maxp(r) if maxp(r)>i else {6:5,12:11,18:17,28:23}[i]
                assert d==p
    print(tally,'clean cases across 23 starting indices, all controls agree')
    for m in range(4):
        cols={choose(s,m)for s in range(1,24)}
        kept={tag(i,m)for i in cols}
        print(sorted(cols),len(cols),len(kept))
        assert len(cols)==9-m and len(kept)==1+m
    # Enumerate the interval covers. No useful address can exceed the last endpoint.
    ends = {s: min(nxt(nxt(s))-1, nxt(s)+s-2) for s in range(1, 24)}
    masks = [sum(1 << (i-1) for i in range(s, e+1)) for s, e in ends.items()]
    found = set()
    for k in range(7):
        for choice in combinations(range(1, max(ends.values())+1), k):
            candidate = sum(1 << (j-1) for j in choice)
            if all(mask & candidate for mask in masks):
                assert k == 6
                found.add(choice)
    assert found == {(1, a, 6, 12, 18, z) for a in (2, 3) for z in range(23, 29)}
    print(len(found), "minimum menus", sum(row[-1]<=23 for row in found), "within 1..23")

def odd():
    labels=[29,37,53,31,41,29]
    edges=[]
    ps=[p for p in range(24,67)if prime(p)]
    for p,q in combinations(ps,2):
        g=p*q
        if gcd(comb(p+22,23),g)==g==gcd(comb(q+22,23),g):
            edges.append((p,q))
    for p,q in zip(labels,labels[1:]):
        g=p*q
        assert (min(p,q),max(p,q)) in edges
        assert gcd(comb(p+22,22),g)==q and gcd(comb(q+22,22),g)==p
    assert not any(all((p,q) in edges for p,q in combinations(t,2)) for t in combinations(ps,3))
    print('Gap 22 product edges',edges)
    print('Odd cycle',labels)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions.')
    pilot();odd()
