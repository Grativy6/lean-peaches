"""Every safe subset, literal budget equations and multinomial line counts.
No external graph package. Bit i*n+j means a wire from i to j.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from compare import run

def subsets(m):
    h=m
    while True:
        yield h
        if not h:break
        h=(h-1)&m

def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m-=z

def pairs(n,g):
    return [divmod(i,n) for i in bits(g)]

def graphs(n):
    mask=(1<<(n*n))-1
    if n==4:mask-=sum(1<<(i*n+i) for i in range(n))
    return subsets(mask)

@lru_cache(None)
def send(n,g):
    """One simultaneous round with no retention."""
    images=[0]
    for i in range(n):
        row=(g>>(n*i))&((1<<n)-1)
        images.extend([row|a for a in images])
    return images

@lru_cache(None)
def close(n,g):
    s=send(n,g)
    spans=[]
    for i in range(n):
        u=1<<i
        while u|s[u]!=u:u|=s[u]
        spans.append(u)
    return spans

@lru_cache(None)
def free_ok(n,g):
    s=send(n,g)
    a=(1<<n)-1
    for _ in range(n):a=s[a]
    return not a

def price(n,g,free):
    # A layer begins with one unrestricted step out of the last closure.
    # All additional free steps may be taken within this layer.
    extend=send(n,g)
    more=send(n,free)
    cost=0
    for a,b in zip(close(n,free),close(n,g)):
        depth=0
        while a!=b:
            depth+=1
            a|=extend[a]
            while a|more[a]!=a:a|=more[a]
        cost=max(cost,depth)
    return cost

def offers(n,g):
    for free in subsets(g):
        if free_ok(n,free):
            yield g^free,price(n,g,free)

def colour(n,g):
    gold=0
    rank=[0]*n
    succ=send(n,g)
    def label(m):
        nonlocal gold
        if not m:return
        walk=[]
        options=m
        unused=m
        while options:
            end=next(bits(options))
            walk.append(end)
            unused^=1<<end
            options=succ[1<<end]&unused
        label(m^(1<<end))
        rank[end]=m.bit_count()-1
        for x in walk[:-1]:
            if succ[1<<end]>>x&1:
                if not (gold>>x)&1:gold|=1<<end
                break
    label((1<<n)-1)
    keep=tolls=0
    for x,y in pairs(n,g):
        bit=1<<(n*x+y)
        a,b=gold>>x&1,gold>>y&1
        if a!=b or rank[x]<rank[y]:keep|=bit
        if (a,rank[x])>=(b,rank[y]):tolls|=bit
    assert free_ok(n,g^tolls) and close(n,g)==close(n,keep)
    assert all(not (tolls&keep)>>(n*y)&((1<<n)-1) for _,y in pairs(n,keep&tolls))
    main=price(n,g,g^tolls)
    path=price(n,keep,keep&~tolls)
    assert main<=path<=n//2
    return gold,sum(v<<(2*i) for i,v in enumerate(rank)),keep,tolls,main,path

def local(n,g,tolls,start):
    free=send(n,g^tolls)
    spend=send(n,tolls)
    for initial in [0,(1<<n)-1]:
        prev=0
        for _ in range(4):
            forced=start|spend[prev]
            # Take the least, then greatest solution at the new level.
            q=initial
            while q!=forced|free[q]:q=forced|free[q]
            yield q
            prev=q

def chart(n,g):
    tariff=list(offers(n,g))
    peak=min(p for h,p in tariff)
    ink=min(h.bit_count() for h,_ in tariff)
    cheap=min(p for h,p in tariff if h.bit_count()==ink)
    best=min(h.bit_count() for h,p in tariff if p==peak)
    for k in range(n+1):
        feasible=[h for h,p in tariff if p<=k]
        if feasible:
            val=min(h.bit_count() for h in feasible)
            winners=[h for h in feasible if h.bit_count()==val]
            union=0
            core=g
            for h in winners:union|=h;core&=h
            outcome=(1,val,len(winners),min(winners),max(winners),union,core,union^core)
        else:outcome=(0,)*8
        yield (0,n,g,k,0,0,*outcome)
    arcs=pairs(n,g)
    names={sum(1<<(n*p[x]+p[y]) for x,y in arcs) for p in permutations(range(n))}
    yield (1,n,g,0,0,0,peak,ink,cheap,best,best-ink,min(names),len(names),g.bit_count())
    paint,rank,keep,h,b,restricted=colour(n,g)
    assert b>=peak
    yield (2,n,g,0,0,0,paint,rank,keep,h,b,restricted,b-peak,h.bit_count())
    for start in range(1<<n):
        yield (3,n,g,h,start,0,*local(n,g,h,start))

def lines(n):
    m=n-1
    # Count by abutting pairs that pay both directions and those paying east only.
    distribution=Counter()
    for both in range(m+1):
        for east in range(m-both+1):
            left=m-east
            right=both+east
            distribution[left,right]=comb(m,both)*comb(m-both,east)
    for k in range(n):
        fit={(x,y):w for (x,y),w in distribution.items() if x<=k and y<=k}
        exact=sum(w for (x,y),w in fit.items() if max(x,y)==k)
        cost=min((x+y for x,y in fit),default=0)
        yield (5,n,0,k,0,0,3**m,len(fit),sum(fit.values()),exact,cost,
               sum(w for (x,y),w in fit.items() if x+y==cost),
               sum(w for (x,y),w in fit.items() if x==y),
               sum(w for (x,y),w in fit.items() if x+y>m))

def build():
    for n in range(5):
        for g in graphs(n):
            yield from chart(n,g)
    for h in subsets(4700):
        for start in range(16):
            yield (4,4,4700,h,start,0,*local(4,4700,h,start))
    for n in range(1,18):yield from lines(n)

def control(rows):
    assert Counter(x[0] for x in rows)=={0:22581,1:4627,2:4627,3:69701,4:1024,5:153}
    assert all(len(x)==14 and min(x)>=0 for x in rows)
    data={r[:6]:r[6:] for r in rows}
    four=[r for r in rows if r[:2]==(1,4)]
    assert Counter(x[6] for x in four)=={0:543,1:3541,2:12}
    assert Counter(x[11] for x in four if x[6]==2)=={4698:12}
    assert Counter(x[11] for x in four if x[10])=={4700:24,5066:24,6876:24}
    assert all(x[6:10]==(1,2,2,3) for x in four if x[10])
    gaps=[x for x in rows if x[0]==2 and x[12]]
    assert len(gaps)==289 and all(x[1]==4 and x[10]==2 for x in gaps)
    assert min((x[2].bit_count(),x[2]) for x in gaps)==(5,406)
    assert data[2,4,406,0,0,0]==(6,216,406,400,2,2,1,3)
    assert data[0,4,406,1,0,0][1:5]==(2,2,6,272)
    assert data[0,4,4700,1,0,0]==(1,3,2,76,4176,4188,64,4124)
    assert data[0,4,4700,2,0,0]==(1,2,2,520,4608,4616,512,4104)
    for t,n,g,h,s,_,*a in rows:
        if t==3:
            assert a[:4]==a[4:]
            assert a[n//2]==send(n,sum(z<<(i*n) for i,z in enumerate(close(n,g))))[s]
        if t==5:
            assert bool(a[2])==(h>=n//2)
            if h==n//2:
                k=n//2
                assert a[2]==comb(2*k,k)+(0 if n%2 else (2*k-1)*comb(2*k-2,k-1))
    def example(h,s):return data[4,4,4700,h,s,0]
    assert sum(not any(example(h,0)) for h in subsets(4700))==33
    assert example(0,0)==(0,)*4+(15,)*4
    assert example(520,4)==example(584,4)==(4,7,15,15)*2
    assert example(76,4)==(7,15,15,15)*2
    assert example(4176,4)==(6,15,15,15)*2
    assert example(4608,8)==(8,13,15,15)*2
    assert data[5,17,0,8,0,0]==(43046721,1,12870,12870,16,12870,12870,0)
    print('PASS 4627 designs and 69701 original sets. 12 tight lines, 72 tradeoffs, 289 avoidable extra steps at four desks.')
    print('PASS C to D stays at two on adding B to C. Both cheaper trips release C to B. At 17 desks, 12870 placements fit eight.')

card=dict(run='Gen 1 #020 × #030 · Two colours',date='28 Dec 2026',
    question='Choose prices before anyone knows who has the original. What budget keeps every reachable desk and rules out unsupported acknowledgements?',
    scope='All directed graphs including loops through three desks, every loopless four-desk graph, every source set on each constructed design and every price placement on the six-arrow challenge. Two-way lines through 17.',
    python='Try every subset of paid links. Grow a free closure for each unit spent. Iterate local equations from both extremes. Count two-way line assignments by binomial coefficients.',
    rust='Try total orders, deduplicate their prices and find all directed distances by min-plus elimination. Add free-cycle starts for possible reports. Grow line counts one pair at a time.',
    shared='Same arrow direction, integer allowance, Boolean reports and prices zero or one. Both implement the same tie-breaking choices for the two-colour construction.',
    finding='Half the number of desks rounded down always suffices and some graphs need it. At four desks 72 labelled loopless graphs require moving from two charges to three to cut the trip from two to one.',
    breakdown='102713 rows across six families. Of 4096 loopless four-desk networks, only 12 need two. A fixed two-colour recipe also spends two on 289 that could use one.',
    limits='The sharp bound has two proofs. Counts are bounded computations. The equations describe evidence in a model. Real receipt authenticity and message timing require other evidence.',
    receipt='python3 -B check.py · CARD.md · inputs.json · MAP.md')

if __name__=='__main__':run(__file__,card,build,control,6)
