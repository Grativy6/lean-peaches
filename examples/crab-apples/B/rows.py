"""Three kinds of evidence about binomial row counts."""
from functools import cache
from math import comb, factorial, isqrt
from pathlib import Path
from pencil import gap, order

WORDS=[bin(int(w,16))[2:].zfill(8285)[::-1] for w in
       Path(__file__).with_name("tapes.hex").read_text().splitlines()]
assert len(WORDS)==16 and all(len(w)==8285 for w in WORDS)


def cases(i):
    if i==101:
        return [(k,n) for k in range(16,65) for n in (k,2*k,2*k+1,2*k+2)]+[(24,524305)]
    if i==102:
        return [(r,j,d) for r in range(16) for j in range(2) for d in range(1,20)]
    if i==106:
        return [(k,m) for k in (16,18,20) for m in range(256)]
    if i==107:
        return [(d,) for d in range(4,93)]
    if i==108:
        return [(n,) for n in range(17,4097)]
    if i==128:
        c=3*(1<<46)
        return [(k,) for k in sorted({*range(c-32,c+33),*(1<<j for j in range(63))})]
    if i==130:
        return [(c,h) for c in (1,144,241,256) for h in range(2,116)]
    if i==133:
        return [(e,) for e in range(672,1177)]
    raise ValueError(i)


def ways(k,n):
    return sum(comb(n,j) for j in range(k+1))


@cache
def ends(k):
    # Horner in the cleared polynomial k! S_k. A surviving residue at
    # d bits has two possible lifts at d+1, using the known period.
    f = [1]
    fact = factorial(k)
    for j in reversed(range(k)):
        f = [u-j*v for u,v in zip([0]+f,f+[0])]
        f[0] += fact//factorial(j)
    p = k.bit_length()-1
    out = {}
    live = list(range(1<<p))
    for d in range(1,2*k+1):
        mask = (1<<(order(fact)+d))-1
        layer = []
        for x in live:
            for n in (x,x+(1<<(p+d-1))):
                y = 0
                for c in reversed(f):
                    y = (y*n+c)&mask
                if y==0:
                    layer.append(n)
        live = layer
        out[d] = live
    return out


def solve(i,q):
    k = q[0]
    if i==101:
        n=q[1]
        x=ways(k,n)
        flags=[int(n>k and x.bit_count()==1), k-gap(k), 1 if k%2 else 1+k-gap(k)]
        for j in (17,19,13):
            m=(1<<j)-1
            flags.extend([n%m,ways(k,n%m)%m])
        return flags
    if i==102:
        r,j,d=q
        needle=bin([85457,20105][j])[2:].zfill(19)[::-1][:d]
        hits=[z for z in range(8286) if needle.startswith(WORDS[r][z:z+d])]
        return [hits[0],len(hits),sum(z+d<=8285 for z in hits)]
    if i==106:
        xs=sorted({a%256 for a in ends(k)[2*k]})
        seen=set()
        collisions=0
        for n in xs:
            collisions += (n&q[1]) in seen
            seen.add(n&q[1])
        return [len(xs),len(seen),int(collisions==0),*xs]
    if i==107:
        xs=ends(46)[k]
        labels=sorted({n%512 for n in xs})
        return [len(xs),len({n%256 for n in xs}),len(labels),*labels]
    if i==108:
        x=ways(16,k)
        u=k.bit_length()-1
        z=order(x)
        return [k%16,u,z,int(x==1<<z),int(z>=10*u),int(z>=(99*u+9)//10)]
    if i==128:
        old = k*k//(1<<46)+1
        sharp = k*k//58905625000000+1
        linear = 3*(k+1)+1
        return [linear,old,sharp,max(linear,old),max(linear,sharp)]
    if i==130:
        c,h=q
        need=c*((1<<(h-1))-1)
        x=isqrt(need-1)+1
        return [x,(x-1)**2//c+1,x*x//c+1]
    if i==133:
        # Pass at the least n admitted by the scale inequalities.
        level=k//84-8
        return [level,int(17**512*(1<<k)<1<<(1024*level))]
    raise ValueError(i)


def inspect(i,rows):
    t=dict(rows)
    if i==101:
        assert all(v[0]==(n==2*k+1) for (k,n),v in rows)
        assert (t[45,91][2],t[46,93][2],t[48,97][2])==(1,45,49)
        assert t[24,524305][3:]==[21,16,18,262144,81,5695]
        return "Row 524,305 at 24 swaps passes two reductions by saturation. At the third, row 81 gives 5,695, which is no power of two. The adjacent caps for 45, 46 and 48 swaps are 1, 45 and 49."
    if i==102:
        def first(d):
            return min((v[0],r,j) for (r,j,b),v in rows if d==b)
        assert first(17)==(3888,11,1) and first(18)==first(19)==(8278,14,0)
        assert t[14,0,18][2]==0 and t[14,0,18][0]+7==8285
        return "At 17 digits a match remains at 3,888. At 18 the first possible match moves to 8,278. Only seven digits overlap there, so requiring the full suffix would hide the boundary."
    if i==106:
        for k,mask in ((16,15),(18,143),(20,175)):
            assert all(t[k,m][0]==k and t[k,m][2]==(mask&m==mask) for m in range(256))
        return "The three smallest masks are 15, 143 and 175. They use four, five and six positions. The candidate counts are 16, 18 and 20 before reserving the separate halfway row."
    if i==107:
        first=min(d for (d,),v in rows if v[2]==44)
        assert t[92,][:3]==[1224,43,44] and 46-gap(46)==44
        assert all(v[2]==44 for (d,),v in rows if d>=first)
        return f"At {first} zeros the nine-bit roster is down to 44. At 92 zeros 1,224 raw residues still reduce to those 44 names. Keeping eight bits merges two of them."
    if i==108:
        assert [x for (x,),v in rows if v[3]]==[33] and all(not any(v[4:]) for _,v in rows)
        assert max((v[2]-v[1],x) for (x,),v in rows if not v[3])==(1,1090)
        return "Row 33 is the only hit here. It scores 27 but misses the stronger zero test. The best miss is 1,090 with score 1. Neither zero rule triggers on this interval."
    if i==128:
        assert all(v[4]>=v[3] for _,v in rows)
        x=min(k for (k,),v in rows if v[1]>v[0])
        assert x==3*(1<<46)+2
        return f"The old square bound first beats the linear rule at k = {x:,}. At the previous allowance the two integer lower bounds tie."
    if i==130:
        assert all(v[1]<1<<(h-1)<=v[2] for (c,h),v in rows)
        assert t[144,15][0]==1536
        return "For factor 144 and a 15-bit target, 1,535 still allows a 14-bit row. Moving to 1,536 forces the next bit. All 456 cutoffs pass on both sides."
    if i==133:
        assert all(bool(v[1])==(924<=e<=979 or e>=1008) for (e,),v in rows)
        return "The scale estimate earns factor 17 at exponents 924–979, loses it for 28 exponents, then earns it again at 1,008. The estimates step up only once every 84 exponents."
    raise ValueError(i)
