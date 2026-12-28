"""Separate, finite controls for ReturnTag. Python 3.11+, no third-party modules."""
from bisect import bisect_left, bisect_right
from collections import Counter
from math import comb, gcd
from functools import cache

if not __debug__:
    raise RuntimeError("Enable assertions")


def sieve(cap):
    t = bytearray(b"\1") * (cap + 1)
    for d in range(2, int(cap**0.5)+1):
        if t[d]:
            t[d*d::d] = bytes((cap - d*d)//d + 1)
    return [i for i in range(2, cap+1) if t[i]]


P = sieve(1_001_024)
def pi(n):
    return bisect_right(P,n)


def floor(n):
    return n if n<=1 else 2 if n<=3 else 2+pi(n)//2


def allowed(s):
    q,r = P[pi(s):pi(s)+2]
    return range(s,min(q+s-2,r-1)+1)


def check_counts():
    # The interval recurrence uses the actual right endpoint independently.
    front = [1]
    while front[-1] <= 1_000_000:
        front.append(allowed(front[-1]).stop)
    for n in range(1_000_001):
        assert bisect_right(front,n)==floor(n)
        if n>=6:
            assert P[pi(n)+1] <= 2*n
    assert front[:3]==[1,2,4]
    assert front[3:]==P[3:3+2*(len(front)-3):2]
    print("All caps 0..1000000 match interval recurrence. Last used",len(front)-1,"next start",front[-1])
    menus=[]
    # Enumerate increasing minimal-size covers via the first uncovered start.
    def visit(s,L):
        if s>23:
            menus.append(tuple(L))
        elif len(L)<6:
            for i in allowed(s):
                stop=s
                while stop<=23 and i in allowed(stop):
                    stop+=1
                visit(stop,L+[i])
    visit(1,[])
    assert sorted(menus)==[(1,a,6,12,18,z) for a in (2,3) for z in range(23,29)]
    print("All twelve six-site menus for 23 independently recovered.")


def budgets():
    # Independently count one-address and one-tag charges on pure prime cases.
    total=0
    for N in range(4,5001):
        j=floor(N)-3
        assert (4 if j==0 else P[2*j+1])<=N<P[2*j+3]
        for a in (2,3):
            L=[1,a,6]+[P[2*t+5]-1 for t in range(j)]
            assert len(L)==floor(N)
            holes = ([2] if a==3 else []) + [4] + P[3:3+2*j:2]
            assert len(holes)==j+a-1
            for s in holes:
                assert s<=N and L[bisect_left(L,s)]>=P[pi(s)]
            total+=1
    print(total,"fixed menus with one compulsory reading-1 target per paid tag")
    for n in range(1,301):
        for b in range(floor(n),pi(n)+3):
            need=max(1,pi(n)+1-b)
            if n<=3:
                assert need==1
                continue
            j=max(0,pi(n)-b)
            assert 3+j+max(0,pi(n)-3-2*j)<=b and 1+j==need
            L=[1,2,6]+[P[2*t+5]-1 for t in range(j)]+[P[v+1]-1 for v in range(3+2*j,pi(n))]
            assert len(set(L))==len(L)<=b
            for s in range(1,n+1):
                assert L[bisect_left(L,s)] in allowed(s)
    print("Every efficient budget split tested through cap 300.")


@cache
def options(s):
    q = P[pi(s)]
    # All schedules used by the fixed plans or any number of joins.
    if s==1:
        return [(1,0,3),(1,0,5)]
    if s<=3:
        return [(3,0,3),(2 if s==2 else 6,0,5)]
    if s<=6:
        return [(6,6,5),(6,0,5)]
    i=pi(s)-1
    k=i if i%2 else i-1
    m=P[k+2]-1
    return [(q-1,0,5),(m,m,P[k+1])]


def read(n,g,i):
    return gcd(g,comb(n,i))


def trials():
    stats=Counter()
    samples=list(range(1,51))+[77,385,1001,2310]
    for p in P[:pi(157)]:
        assert all(comb(2*p-1,k)%p for k in range(2*p))
        for s in range(1,p):
            n=p+s-1
            assert all((comb(n,k)%p==0)==(s<=k<p) for k in range(n+1))
            for g in {0,1,2,77,p,p**2,*[p*u for u in samples]}:
                x,y=read(n,g,s-1),read(n,g,s)
                assert y//gcd(x,y)==gcd(g,p)
                stats["neighbors"]+=1
                if g%p or x!=1:
                    continue
                for i,t,w in options(s):
                    assert 0<i<n
                    R=read(n,g,i)
                    factors=[q for q in P[:pi(n)] if R%q==0]
                    top=max(factors,default=0)
                    got=(top if top>t else w) if t else (w if R==1 else top)
                    assert got==p,(n,g,s,p,i,R,got)
                    stats["hit" if R%p==0 else "one" if R==1 else "nonunit miss"]+=1
    print("Direct Pascal checks, primes through 157",dict(sorted(stats.items())))
    # Same case fields visible to different observers.
    assert [read(n,77,i) for n in (12,16) for i in (5,6)]==[11,77,7,77]
    assert [(read(n,77,n-p),read(n,77,i)) for n,p,i in [(7,7,1),(18,11,12)]]==[(1,7),(1,7)]
    # Without the promise, even row and test number may coincide.
    assert read(7,35,1)==read(7,35,6)==7
    assert read(7,35,0)==1 and read(7,35,2)==7
    # The two-prime bound is sharp at its lower endpoint.
    assert P[pi(5)+1]==11
    print("Sharp controls: gap p-1, cap 5 for two primes, row 7 at g=35 without the clean prior.")


if __name__=="__main__":
    check_counts()
    budgets()
    trials()
    print("PASS #069 and #072. These are finite controls. See the shared laws for all ranges.")
