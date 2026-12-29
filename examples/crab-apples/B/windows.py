"""Tests of exactly what the width and digit reports can decide."""
from functools import cache
from fractions import Fraction

# Consecutive opposite pairs in the published SignReport.finalMarks.
PAIRS = [[56,0],[106,1],[156,0],[205,1],[263,0],[350,1],[477,0],[666,0],[949,0],[1370,0],[2001,1],[2942,1],[4350,0],[6462,0],[9626,1],[14371,1],[21483,0],[32153,1],[48153,1],[72148,0],[108140,0],[162123,1],[243099,0],[364558,0],[546743,0],[820020,1],[1229931,0],[1844798,1],[2767093,0],[4150535,1],[6225695,1],[8388609,0]]
CAP = 12582826


def cases(i):
    if i == 126:
        return [(m,) for m in range(91,1025)]
    if i == 127:
        return [(m,t) for m in range(28,121) for t in probes(m)]
    if i == 131:
        return [(m,q,r) for m in (28,31,32,64,91,127,128,256,2048,32767,32768,65536)
                for q in range(2,m.bit_length()) for r in range(3)]
    if i == 136:
        return [(m,) for m in (28,32,64,91)]
    if i == 138:
        return [(m,) for m in list(range(28,141)) + [2**112-1,2**112,2**112+1]]
    if i == 140:
        return [(n,j) for n in range(1,13) for j in range(n+1)]
    if i == 144:
        return [(r,) for r in range(65)]
    raise ValueError(i)


def probes(m):
    p = m.bit_length()-1
    b = 1<<(m-p)
    u = 1<<(m+p-(1<<p))
    return sorted({1,b-1,b,b+1,b+2,b+u-1,b+u,b+b//2,2*b-1,2*b})


def passes(m,q,r,t,s):
    block,rem = divmod(t,1<<(m-s))
    return (q+2*r<=s<m.bit_length() and block>0 and block%(1<<(2*r))==0
            and 0<rem<1<<(m-s-1) and rem<1<<(m+s-(1<<s)))


def flips(p):
    # Build the entire truth table column by column using periodic masks.
    h = 13 if p==4 else 2*p+6
    size = 1<<h
    all_rows = (1<<size)-1
    def plane(j):
        return all_rows//((1<<(1<<j))+1) << (1<<j)
    bit = {j:plane(h+1-j) for j in range(2,h+1)}
    tail = plane(0)
    danger = 0
    for lo,hi in [(128,132),(256,265),(384,397)]:
        group = 1<<(h-9)
        danger |= ((1<<((hi+1-lo)*group))-1) << (lo*group)
    good = all_rows ^ (danger & tail)
    for a,b in [(5,13)] + [(s+1,2*s+6) for s in range(5,p+1)]:
        mask = 0
        for j in range(a,b+1):
            mask |= bit[j]
        good &= mask
    changes = [((good ^ (good>>step)) & (all_rows ^ plane(j))).bit_count()
               for j in range(h) for step in [1<<j]]
    return [h,good.bit_count(),*changes]


@cache
def reaches(j):
    def first(test):
        a,b = 64,CAP+1
        while a<b:
            m = (a+b)//2
            if test(m,m.bit_length()-1):
                b=m
            else:
                a=m+1
        return a
    return (first(lambda m,p:m-p>j),
            first(lambda m,p:min(m-58,(2*m+7*p+17)//3)>j))


def first_gap(skip,value):
    # Merge all width intervals where a particular color is visible.
    reach=64
    for num,(j,b) in enumerate(PAIRS):
        delta=b^value
        if 2*num+delta==skip:
            continue
        start,end=reaches(j+delta)
        if start>reach:
            break
        reach=max(reach,end)
    return reach


def solve(i,q):
    m = q[0]
    p = m.bit_length()-1
    if i == 126:
        # Enumerate every feasible auxiliary width in the source inequality.
        best = max(min(m-3*g,(1<<(g-1))-m-1)
                   for g in range(2,(m-1)//6+1) if (g+3)*(g+6)//2<m)
        old = m-3*p-10
        return [old,best,best-old]
    if i == 127:
        t=q[1]
        return [p,int(t<=1<<(m-p)),int(t<=1<<(1<<p)),int(passes(m,p,0,t,p) and t%2==1)]
    if i == 131:
        _,q0,r=q
        pairs=[]
        for s in range(q0,p):
            for z in range(s+1,p+1):
                t=(1<<(m+2*r-s))+(1<<(m+2*r-z))+(1<<r)
                if (t<=1<<(m+1-q0) and passes(m,q0,r,t,s) and passes(m,q0,r,t,z)
                    and t%(1<<(m-s))!=t%(1<<(m-z))):
                    pairs.extend([s,z])
        return [len(pairs)//2,*pairs]
    if i == 136:
        return flips(p)
    if i == 138:
        # Intersect the permitted forced-zero bands for whole groups of samples.
        bands = [(7,13)]
        if p>=7:
            bands.append((112,121))
        if p>=112:
            bands.append(((1<<112)-122,(1<<112)-112))
        total = accepted = 1
        for a,b in bands:
            assert b<=m
            total <<= b-a+1
            accepted *= sum(1 for word in range(1<<(b-a+1)) if any((word>>j)&1 for j in range(b-a+1)))
        return [len(bands),accepted,total,65536*accepted-64897*total]
    if i == 140:
        n,j=q
        coeff=[Fraction(1,2)]
        for h in range(n+1):
            if h!=j:
                coeff=[v-(1<<h)*u for u,v in zip(coeff+[0],[0]+coeff)]
        values=[sum(c*(1<<h)**k for k,c in enumerate(coeff)) for h in range(n+1)]
        return [sum((y==0)<<h for h,y in enumerate(values)),int(2*coeff[-1]),
                int(values[j]*2)%1000003, 2+n*j-(int(values[j]*2)&-int(values[j]*2)).bit_length()]
    if i == 144:
        return [first_gap(m,0),first_gap(m,1)]
    raise ValueError(i)


def inspect(i,rows):
    table=dict(rows)
    if i == 126:
        assert {v[2] for _,v in rows}=={1,2,3,4}
        assert table[128,][2]==4 and table[128,][1]==table[127,][1]+1
        return "The optimized multiplier exponent gains one to four places. At 128 it gains four over the old rule, yet only one over the optimum at 127."
    if i == 127:
        assert all(not (v[3] and v[1]) for _,v in rows)
        assert table[28,2**24+1][-1] and not table[28,2**24+2][-1] and not table[28,2**24+2**16][-1]
        assert all(v[2] for (m,t),v in rows if 32<=m<37 or 64<=m<70)
        return "At width 28, B + 1 clears the digit conditions but B + 65,536 lands on the excluded edge. At 32 through 36 the small-size test covers even 2B."
    if i == 131:
        assert not table[32767,2,1][0] and table[32768,2,1]==[1,4,15]
        return "With one trailing zero and q = 2, the first simultaneous distinct offsets arrive at width 32,768. Only the split pair 4 and 15 works there."
    if i == 136:
        assert all(min(v[2:])>0 and len(v)==v[0]+2 for _,v in rows)
        assert table[91,]==table[64,] and table[91,][0]==18
        return "All 18 requested digits matter at width 91. Even the last bit changes the decision on " + f"{table[91,][2]:,} pairs of compressed inputs."
    if i == 138:
        assert all(v[-1]>0 for _,v in rows)
        assert table[127,][:3]==[1,127,128] and table[128,][:3]==[2,129921,131072]
        assert table[1<<112,][0]==3
        return "One window accepts 127 of 128 patterns. At width 128 a second window excludes 127 more patterns on the expanded grid. The third still leaves the certified share above 64,897/65,536."
    if i == 140:
        for n in range(1,13):
            masks=[table[n,j][0] for j in range(n+1)]
            assert max(masks)<(1<<(n+1))-1 and sum(masks)==n*((1<<(n+1))-1)
        assert all(v[1]==1 and v[-1]>0 for _,v in rows)
        return "At degree 12 every order is confirmed in 12 of 13 rows. Each row misses a different order and keeps leading coefficient ½. Pooling the confirmations would give a false guarantee."
    if i == 144:
        assert sorted(table[64,])==[CAP,CAP+1] and all(min(table[r,])<=12000000 for r in range(64))
        return "The 64 supplied digits cover every width from 64 to 12,582,825. Every single deletion opens a gap by twelve million. The next width loses one of the colors."
    raise ValueError(i)
