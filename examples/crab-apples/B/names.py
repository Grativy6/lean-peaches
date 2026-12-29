"""What the labels still hide. Named records live in split.in and turns.in."""
from functools import cache
from math import comb, gcd, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPLITS = [tuple(map(int,line.split())) for line in (HERE/'split.in').read_text().splitlines()]
PICKED = 71270956347639663183344833735945298490015588005028887247722737190794347750096912
TURNS = [tuple(int(t,16) for t in line.split()) for line in (HERE/'turns.in').read_text().splitlines()]
STOPS = [11503,163,1621]


@cache
def ways(n):
    return sum(comb(n,j) for j in range(17))


def primes(q):
    flags = bytearray([1])*(q+1)
    for i in range(2,q+1):
        if flags[i]:
            if i>16:
                yield i
            for z in range(2*i,q+1,i):
                flags[z]=0


def cases(i):
    if i==137:
        return [(n,) for n in range(17,3360)]
    if i==139:
        return [(0,)] + [(j,) for j in range(1,65)]
    if i==141:
        return [(a,b) for b in range(37) for a in range(b+1)]
    if i==147:
        return [(d,) for d in range(185)]
    if i==149:
        return [(t,p) for t,q in enumerate(STOPS) for p in primes(q)]
    raise ValueError(i)


@cache
def lift(r):
    # Both lifts are tried. Exactly one pays for the next trailing zero.
    for d in range(33):
        r, = [x for x in (r,r+(16<<d)) if ways(x)%(2<<d)==0]
    return r


@cache
def front(n):
    delta = ways(n)-(1<<4200)
    assert 0<delta<1<<4200
    return [4200-delta.bit_length(),(delta & -delta).bit_length()-1,
            sum(delta%p==0 for p in primes(82)),ways(n)%83]


@cache
def image(q):
    # The domain for the prime image is a complete residue system.
    return {ways(n)%q for n in range(q)}


def solve(i,q):
    x = q[0]
    if i==137:
        n=x
        a=n%8 in (1,7)
        b=n%2==1 and ((n+1)//2)%8 in (1,7)
        price = (n+1)//gcd(n+1,ways(n)-1)
        return [n%16,int(a),int(b),int(a and b),price,int(ways(n).bit_count()==1)]
    if i==139:
        v=(-32*pow(1<<36,-1,6435))%6435
        if v%2==0:
            v+=6435
        n=33 if x==0 else 33+((v+(x-1)*12870)<<36)
        return [n,n%16,n%6435,n%3,ways(n).bit_count()]
    if i==141:
        a,b=q
        tags = [lift(r) for r in (1,2,3,10)]
        fixed = [(n>>a & 1)+2*(n>>b & 1) for n in tags]
        adaptive = [(n & 1)+2*(n>>(1 if n%2 else 3) & 1) for n in tags]
        return [len(set(fixed)),*fixed,*adaptive]
    if i==147:
        d=x
        j,(lo,hi,h,n) = next((j,r) for j,r in enumerate(SPLITS) if r[0]<=d<=r[1])
        a,b,s,p = front(n)
        assert h==a and b>=hi and b>=d
        fixed = front(PICKED)
        return [j,a,b,s,p,int(a+d>=184),int(a+d>=185),
                int(d<=166 and fixed[0]+d>=166 and fixed[1]>=d),int(pow(2,4200,83) in image(83))]
    if i==149:
        t,p=q
        n,b=TURNS[t]
        a,c=ways(n)%p,pow(2,b,p)
        final = []
        if p==STOPS[t]:
            period=lcm(*range(1,71))
            final=[int(pow(2,16+(18+j*71)*period,11503) in image(11503)) for j in range(3)]
        return [a,c,int(a==c),int(c in image(p)) if p==STOPS[t] else 2,*final]
    raise ValueError(i)


def inspect(i,rows):
    t=dict(rows)
    if i==137:
        assert {v[0] for _,v in rows if v[3]}=={1}
        assert {v[0] for _,v in rows if v[1]}=={1,7,9,15}
        assert min(n for (n,),v in rows if v[4]==1680)==3359
        assert [n for (n,),v in rows if v[5]]==[33] and ways(33)==1<<32
        return "Reading n alone leaves four endings. Asking the neighbor as well leaves 0001. Row 33 passes both with exponent 32, so the test alone cannot certify a prime exponent."
    if i==139:
        assert t[0,]==[33,1,33,0,1] and t[2,]==[1404832262914081,1,1,1,375]
        assert all(v[1:4]==[1,1,1] and v[4]>1 for (j,),v in rows if j)
        return "All 64 rivals share 36 low bits with 33. They pass the later remainder tests, yet none is a hit. The published rival has 375 ones in its count."
    if i==141:
        winners=[(a,b) for (a,b),v in rows if b<11 and v[0]==4]
        assert winners==[(0,10)] and all(len(set(v[5:]))==4 for q,v in rows)
        assert lift(1)==33+(1<<36)
        return "Among the first eleven positions only 1 and 11 separate all four records as a fixed pair. After asking 1, choosing 2 or 4 works. The first record agrees with 33 through position 36."
    if i==147:
        assert all(v[3]==16 and v[4]!=30 and v[5] and v[8]==0 for _,v in rows)
        assert [d for (d,),v in rows if not v[6]]==[21,117]
        assert [d for (d,),v in rows if v[7]]==list(range(76,85))
        assert front(PICKED)==[90,84,16,49] and pow(2,4200,83)==30 and 30 not in image(83)
        chosen = [t[d,] for d in (19,40,65,90,112,132,153,166)]
        assert all(any(a+d>=166 and b>=d for _,a,b,*_ in chosen) for d in range(167))
        return "Eight supplied rows cover every split of 166. The catalogue covers all splits at 184 and misses 21 and 117 at 185. Modulo 83 the target is 30, outside the whole count image."
    if i==149:
        p70=lcm(*range(1,71))
        alias=16+18*p70
        for s,q in enumerate(STOPS):
            n,b=TURNS[s]
            assert (b-alias)%(3*71*p70)==s*71*p70
            assert all(v[2] for (turn,p),v in rows if s==turn and p<q)
            assert t[s,q][2:]==[0,0,0,0,0] and ways(n).bit_count()>1
        assert sum(i==0 and p<11503 for (i,p),v in rows)==1381
        assert all((TURNS[0][1]-37002008445610036842837247278254416)%lcm(*range(1,k+1))==0
                   for k in range(71,83))
        assert [pow(2,alias+71*p70*j,11503) for j in range(3)]==[10441,2387,10178]
        assert image(11503).isdisjoint([10441,2387,10178])
        return "One wrong row and one fixed exponent pass 1,381 tests before 11,503. The other turns fail at 163 and 1,621. All three final target residues lie outside the count image."
    raise ValueError(i)
