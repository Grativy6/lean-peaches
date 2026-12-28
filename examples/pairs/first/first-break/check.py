"""Rebuild the Rocq suggestions and check the prices by a different algorithm.
The full-row proofs do not assume the reflected-column convention used here.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, gcd, prod
from proposals import BASE, POOL, PRICES, hints, sources

if not __debug__:
    raise RuntimeError("Keep assertions on")

PRIMES=[x for x in range(2,821) if all(x%k for k in range(2,int(x**.5)+1))]
CORE=(2,5,7,41,43)
FOUR=(269,271,809,811)


@cache
def patterns(m):
    # One bit for every subset. Bit k describes the roster with code k.
    cols=[0]*m
    sizes=[0]*(m+1)
    for i in range(m):
        step=1<<i
        block=(1<<step)-1
        cols[i]=((1<<(1<<m))-1)//((1<<(2*step))-1)*block
    for k in range(1<<m):
        sizes[k.bit_count()] |= 1<<k
    return tuple(cols),tuple(sizes)


def prices(n,ps,steps):
    assert ps and len(set(ps))==len(ps) and all(p in PRIMES for p in ps)
    vals=[comb(n,i) for i in range(1,n//2+1)]
    # Recheck domination with the real coefficients on the half row.
    def support(p):
        return sum(1<<j for j,x in enumerate(vals) if x%p==0)
    cover=[support(p) for p in ps]
    for p in PRIMES:
        if p>n:
            break
        bits=support(p)
        assert any(bits&q==bits for q in cover)
    m=len(ps)
    groups=set()
    for x in vals:
        groups.add(tuple(j for j,p in enumerate(ps) if x%p))
    absent,sizes=patterns(m)
    all_bits=(1<<(1<<m))-1
    # A state marks the primes rejected by at least one chosen column.
    reachable=1
    winners=[]
    for k in range(steps+1):
        if k:
            nxt=reachable
            for v in groups:
                arr=reachable
                for j in v:
                    arr=(arr & ~absent[j]) | ((arr & absent[j])<<(1<<j))
                nxt |= arr
            reachable=nxt
        # Rejecting every representative means gcd one. Every other
        # reachable state defeats each subroster of its rejected primes.
        losing=reachable & (all_bits ^ sizes[m])
        for j in range(m):
            losing |= (losing & ~absent[j])>>(1<<j)
        good=all_bits^losing
        b=next(i for i,t in enumerate(sizes) if good&t)
        winners.append((b,good&sizes[b],good))
    return winners


def check_prices():
    count=0
    for n,(ps,bs) in hints().items():
        W=prices(n,ps,len(bs))
        assert all(i<=j for i,j in zip(bs,bs[1:]+[len(ps)]))
        for (m,opts,_),b in zip(W,bs+[len(ps)],strict=True):
            assert m==b and (opts>>((1<<b)-1))&1,(n,b)
            count+=1
    print("818 earlier rows:",count,"optimal prefix checks through saturation")
    W=prices(820,POOL,6)
    assert [b for b,_,_ in W]==PRICES
    # Recompute the complete three-column roster set in an expanded pool.
    def choices(ps,bits):
        return {frozenset(p for j,p in enumerate(ps) if mask>>j&1)
                for mask in range(1<<len(ps)) if bits>>mask&1}
    three=choices(POOL,W[3][1])
    four=choices(POOL,W[4][1])
    expanded=[269,809]+POOL
    wide=prices(820,expanded,4)
    alts=choices(expanded,wide[3][1])
    assert alts=={frozenset([*CORE,p]) for p in FOUR}
    assert three=={frozenset([*CORE,p]) for p in [271,811]}
    assert four=={frozenset([2,3,5,7,13,41,43,163,409])}
    assert not any(x<=y for x in three for y in four)
    # Test the two flexible charge placements with actual masks.
    fixed=[{2},{2,41},{2,5,7,41},set(CORE)|{271},set(next(iter(four))),set(POOL[:-1]),set(POOL)]
    for at in (3,4):
        plan=fixed.copy()
        plan[at]=set(CORE)|{163,409} if at==3 else plan[4]|{271}
        assert all(x<=y for x,y in zip(plan,plan[1:]))
        for k,x in enumerate(plan):
            mask=sum(1<<POOL.index(t) for t in x)
            assert W[k][2]>>mask&1 and len(x)==PRICES[k]+(k==at)
    print("820:",PRICES,"no nested step from 3 to 4, both spare placements checked")
    print("Reduced three-column minima",len(three),"expanded",len(alts))


def check_examples():
    coeff=[comb(820,i) for i in range(411)]
    target=prod(FOUR)
    # Recreate the 15 December allpanels.py experiment with direct gcds.
    # A missed panel must reject the next unremoved core prime somewhere.
    miss={p:[i for i in range(1,411) if coeff[i]%p] for p in CORE}
    panels={}
    def walk(v,ix):
        if v==1:
            return
        p=next((p for p in CORE if v%p==0),None)
        if p is None:
            assert len(ix)==3 and v%target==0
            panels[tuple(sorted(ix))]=v
        elif len(ix)<3:
            for i in miss[p]:
                walk(gcd(v,coeff[i]),ix+[i])
    walk(0,[])
    assert len(panels)==120 and len(set(panels.values()))==116
    assert gcd(*panels.values())==target
    assert all(gcd(x,y)!=target for x,y in combinations(panels.values(),2))
    best=Counter()
    for a,b,c in combinations(panels,3):
        if gcd(panels[a],panels[b],panels[c])==target:
            best[len(set(a+b+c))]+=1
    assert best=={7:12,8:48,9:120}
    positions=sorted(set(i for panel in panels for i in panel))
    codes={i:1<<k for k,i in enumerate(positions)}
    groups=[(sum(codes[i] for i in I),v) for I,v in panels.items()]
    six=[]
    for U in combinations(positions,6):
        mask=sum(codes[i] for i in U)
        vals=[v for t,v in groups if t&mask==t]
        if gcd(*vals)==target:
            six.append(U)
    assert six==[(15,41,82,164,260,410),(15,41,82,260,328,410)]
    for z in [164,328]:
        cases=[panels[(15,82,260)],panels[tuple(sorted((15,260,z)))],panels[(15,260,410)]]
        assert gcd(*cases)==19*target
        assert gcd(*cases,panels[(15,41,260)])==target
    print("120 missed triples on",len(positions),"reflected positions, 116 gcds")
    print("Exact common gcd",target,"triple-set counts by union size",sorted(best.items()))
    print("All six-position supports with this exact gcd after reflection",six)


if __name__=="__main__":
    for name,text in sources():
        assert (BASE/"rocq/pinned"/name).read_bytes()==text.encode(),name
    check_prices()
    check_examples()
    print("PASS #071. The row and teaching proofs are separate from these computations.")
