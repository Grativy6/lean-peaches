"""Addresses, children and named moves. Inputs are ordinary nonnegative integers."""
from functools import lru_cache
from pencil import make, product, order

K = 1082027908414798
B = 26496745749838
A = 2*B + 1
TWINS = (1038076369135624, 911008822460434, 1067625790570534,
         103583370444822, 1002456669085707, 1043008923369487)
EARLY = [(8,9,[187,206,315,334]), (9,10,[571]), (9,11,[1102,1614]),
         (10,13,[78,6222]), (11,15,[10318,18510]), (12,17,[26702,59470]), (13,18,[125006])]
LATE = [(7699581298329487665230,74,70), (1745151667409802762299,72,72)]


@lru_cache(maxsize=160)
def lens(k,deep=False):
    if not deep and k < 65536:
        return make(k)
    # Compute the entire row by exact divisions. Reducing the weights
    # only after each quotient preserves all low 224 coefficient bits.
    weights = [1]
    w = 1
    for j in range(1,224):
        w = (-2*w*(k-j+1))//j
        weights.append(w%(1<<224))
    @lru_cache(maxsize=96)
    def read(a,d):
        if d < 18:
            return product(k,a,d,weights)
        # At depth 70 nearly all the product coefficients vanish. Trim
        # the zeros only after reducing both polynomials modulo 2^224.
        mask = (1<<224)-1
        den = [1]
        num = [weights[a] if a<224 else 0]
        for j,wj in enumerate(weights):
            if (a-j)%(1<<d)==0:
                continue
            h = order(a-j)
            y = 1<<(d-h)
            if not (wj*y & mask):
                continue
            x = (a-j)>>h
            den.append(0)
            num.append(0)
            for r in range(len(den)-1,0,-1):
                num[r] = (x*num[r]+y*(num[r-1]+wj*den[r-1])) & mask
                den[r] = (x*den[r]+y*den[r-1]) & mask
            num[0] = x*num[0]&mask
            den[0] = x*den[0]&mask
            while not num[-1] and not den[-1]:
                num.pop()
                den.pop()
        return min((order(c),-j) for j,c in enumerate(num) if c)[1]*-1
    return read


def split(k,a,d):
    f = lens(k,d>=60)
    p,l,r = f(a,d),f(a,d+1),f(a+(1<<d),d+1)
    assert p+1>=l+r
    return [p,l,r,p+1-l-r]


def cases(i):
    if i == 109:
        return [(t,) for t in range(32)]
    if i == 112:
        keys = {n ^ (j<<(w-1)) for _,w,ns in EARLY for n in ns for j in (0,1)}
        keys.update(b+(j<<w) for b,w,_ in LATE for j in range(8))
        return [(k,d) for k in sorted(keys) for d in (8,9,10,11,12,13,14,69,70,71,72,73)]
    if i == 113:
        return [(b,t) for b in (59,78) for t in range(1,39)]
    if i == 114:
        return [(k,) for k in range(512)]
    if i == 115:
        return [(a,d,k) for a,d in [(10,7),(18,12)] for k in range(1<<d)]
    if i == 117:
        return [(t,) for t in range(64)]
    if i == 118:
        return [(b+(j<<w),d) for b,w,d in LATE for j in range(8)]
    if i == 120:
        return [(x ^ delta,) for x in TWINS for delta in (0,1)]
    raise ValueError(i)


@lru_cache(maxsize=None)
def pool(b,t):
    # Word k fixes 7+2t low bits. Keep branches only until their
    # first decision. Extend decided words by a factor of four.
    if not t:
        return 0,0,{b:138}
    lost,divided,live = pool(b,t-1)
    lost *= 4
    divided *= 4
    pending = {}
    for k,a in live.items():
        for u in range(4):
            x = k+(u<<(5+2*t))
            p,l,r,cost = split(x,a,7+t)
            assert p==3
            if cost==2:
                lost += 1
            elif l==r==2:
                divided += 1
            else:
                assert sorted([l,r])==[1,3]
                pending[x] = a if l==3 else a+(1<<(7+t))
    assert lost+divided+len(pending)==4**t
    return lost,divided,pending


def solve(i,q):
    k = q[0]
    if i == 109:
        k = K + (k<<53)
        w = k*(k.bit_length()+2)
        a,c = (split(k,x,d)[3] for x,d in ((138,8),(99,54)))
        return [k,a,c,k-a-c,2*k*(3*w+4)+2*w+2]
    if i == 112:
        return split(k,138,q[1])
    if i == 113:
        lost,div,live = pool(*q)
        return [lost,div,len(live),*(x for pair in sorted(live.items()) for x in pair)]
    if i == 114:
        m = (137-k)%512
        x,y = (split(n,138,8)[3] for n in (k,m))
        return [m,x,y,int(x!=y)]
    if i == 115:
        a,d,k = q
        m = (a-1-k)%(1<<d)
        return [m,*split(k,a,d),*split(m,a,d)]
    if i == 117:
        k = B+(k<<46)
        return [k,*split(k,A,47),*split(k,99,49),*split(k,99,54)]
    if i == 118:
        d = q[1]
        first = next(x for x in range(8,14) if split(k,138,x)[1:3]==[2,2])
        direct = split(k,138,d)[3]
        right = split(k,138+(1<<d),d+1)[3]
        return [first,direct,right,int(direct+right>0) << (83-(77 if d==70 else 75))]
    if i == 120:
        # Reduced degrees, including the sample count. No extra
        # subtraction for an empty child beyond samples 0..K.
        a = q[0]
        deg = lambda x,d: (K-x)//(1<<d) + lens(K)(x,d)
        return [deg(a,54),deg(a,55),deg(a+(1<<54),55),split(K,138,8)[3],split(K,99,54)[3]]
    raise ValueError(i)


def inspect(i,rows):
    t = dict(rows)
    if i == 109:
        assert all(r[1:4]==[2,2,r[0]-4] for _,r in rows)
        assert len({r[-1] for _,r in rows})==len(rows)
        return "Each tested allowance loses two places at 138 and another two at 99. The resulting late-hit ceiling is k − 4, while the row cutoff changes with k."
    if i == 112:
        for (k,d),r in rows:
            flag = any(d==q and k%(1<<w) in ns for q,w,ns in EARLY)
            flag |= any(d==q and k%(1<<w)==b and ((k>>w)&3)!=(0 if q==70 else 2)
                        for b,w,q in LATE)
            assert r[3] == 2*flag,(k,d,r)
        b = LATE[0][0]
        assert t[b,70][3]==0 and t[b+(1<<75),70][3]==2
        return "Changing bit 75 alone creates a depth-70 loss at 138. The two allowances already separated their earlier pair at depth 13. The odd examples can return at 72."
    if i == 113:
        for b in (59,78):
            assert t[b,1][:3]==[2,0,2]
            for j in range(2,39):
                x,y,n = t[b,j][:3]
                assert x+y+n==4**j
                assert (4*x==3*4**j and n==0) if b==59 else (12*x+32==11*4**j and n==4)
        return "At step 38 the 78 side still has four live words among 4³⁸ possibilities. The 59 side has none from step two on. Each output lists the live words and their addresses."
    if i == 114:
        assert [k for (k,),r in rows if r[3]] == [187,206,443,462]
        assert t[187,][1]!=t[443,][1] and t[187,][3]==t[443,][3]
        return "Only four directed comparisons break the mirror. At 187 and 443 the discrepancy is the same, but which side pays reverses. The ninth bit matters to payment."
    if i == 115:
        assert all(r[1:5]==r[5:] for _,r in rows)
        assert t[10,7,78][:5]==[59,2,0,3,0]
        assert t[10,7,14][-1]==2
        return "Every tested reflection agrees on the entire local split. At 10 the pair 78 and 59 transfers, whereas 14 and 123 lose two. The agreement need not persist below that fork."
    if i == 117:
        assert all(r[1:5]==([2,2,1,0] if j%2==0 else [2,1,2,0]) for (j,),r in rows)
        assert t[15,][0]==K and t[15,][-1]==2 and t[0,][-1]==0
        return "The first fork swaps child indices 2 and 1 with zero loss. At address 99, the short and long examples still agree on loss at depth 49 but differ by two at depth 54."
    if i == 118:
        for d,total in [(70,448),(72,1792)]:
            hits = [r for (_,q),r in rows if q==d]
            assert all(r[0]==(13 if d==70 else 9) for r in hits)
            assert sum(r[1] for r in hits)==12 and sum(r[2] for r in hits)==2
            assert all(r[1]+r[2]<=2 for r in hits) and sum(r[3] for r in hits)==total
        return "Six of eight lose at the returning split. One more loses just to the right. This adds 448 even and 1,792 odd words on the 83-bit grid, after earlier separation."
    if i == 120:
        for (x,),r in rows:
            assert r==([2,1,1,2,2] if x in TWINS else [1,1,0,2,2])
        return "Each named 54-bit ending carries two places that separate at bit 55. Flipping its lowest bit leaves only one. Two disjoint losses elsewhere account for four missing places."
    raise ValueError(i)
