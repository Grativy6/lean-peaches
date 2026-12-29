"""Two ways to read a stripe. Cases use leaf positions starting at zero."""
from functools import cache
from pencil import gap, losses, make

# The 29 tests of FourReadings.Keys, followed by StripeTable.lean's 21
# sufficient tests. For the latter, keep the actual disk for each class.
KEYS = {7:[14,46,91,123],8:[110,155,238],9:[187,206,283,315,334],
        10:[27,539],11:[443,462,571,974,1102,1467,1595,1614],
        12:[29,1012],13:[78,1998],14:[1053,1486,2036]}
TABLE = [(14,7,10,7),(27,6,10,7),(29,12,18,12),(46,6,10,7),
         (78,13,138,10),(123,7,10,7),(187,9,138,8),(206,9,138,8),
         (315,9,138,8),(334,9,138,8),(443,10,394,9),(462,11,394,9),
         (571,10,138,9),(974,11,394,9),(1012,11,18,12),(1053,11,18,12),
         (1102,11,138,9),(1486,12,394,10),(1614,11,138,9),
         (1998,13,906,10),(2036,14,4114,13)]
screen = {n for w,starts in KEYS.items() for r in starts for n in range(r,16384,1<<w)}
routes = {n:(a,d) for r,w,a,d in TABLE for n in range(r,16384,1<<w)}


def cases(study):
    if study == 11:
        return [(t,) for t in range(16)]
    if study == 12:
        return [(s,) for s in range(128)] + [(6063,)]
    if study == 116:
        return [(k,) for k in range(16384)]
    if study == 122:
        return [(b,m) for b in range(64) for m in range(3,9)]
    if study == 146:
        return [(k,) for k in range(2049)]
    raise ValueError(study)


@cache
def cut(k,a,d):
    f = make(k)
    return f(a,d)+1-f(a,d+1)-f(a+(1<<d),d+1)


def solve(study,q):
    k = q[0]
    if study == 11:
        b = 16 + 2*k
        return [b, gap(b), cut(b,10,7)]
    if study == 12:
        flags = [cut(k+j,10,7)>0 for j in range(45)]
        return [flags.index(True),sum(flags),sum(v<<j for j,v in enumerate(flags)),
                sum(gap(k+j) for j in range(44)) if k==6063 else -1]
    if study == 116:
        return [int(k in screen), int(k in routes), cut(k,*routes[k]) if k in routes else -1]
    if study == 122:
        b,m = q
        old = gap(b)
        diffs = [gap(b+(t<<m))-old for t in range(1,(1<<(m//3))+1)]
        assert all(x%2 == 0 for x in diffs)
        u = b-old-b%2
        bill = sum(max(x,0)//2 for x in diffs)
        fits = min(diffs)>=0 and max(diffs)<=2*u and bill<=max(0,3*b-1)*u
        return [old,u,bill,int(fits),*diffs]
    if study == 146:
        ds = losses(k)
        return [int(k%32 in (14,27)),k-gap(k),gap(k),len(ds),
                *(v for a,d,_ in sorted(ds) for v in (a,d))]
    raise ValueError(study)


def inspect(study,rows):
    data = {q[0]:r for q,r in rows}
    if study == 11:
        assert [i for i,r in data.items() if r[1]] == [15]
        assert data[15] == [46,2,2]
        return "Every proper subset of the four shifts keeps all roots. Taking all four lands at 46, where two go missing at address 10."
    if study == 12:
        assert [s for s in range(128) if data[s][0]==44] == [47]
        assert data[6063]==[44,1,1<<44,0]
        return "Only start 47 modulo 128 escapes this split for 44 positions. At 6,063 all 44 full counts survive the entire tree. Position 45 loses two at the tested split."
    if study == 116:
        first = {k for k,r in data.items() if r[0]}
        second = {k for k,r in data.items() if r[1]}
        assert first < second and (len(first),len(second))==(975,989)
        assert len([k for k in first if k<=2048]) == 127
        assert min(second-first)==3060 and all(data[k][2]==2 for k in second)
        assert all(any((k^(1<<j)) not in first for k in first) for j in range(14))
        return "Both screens flag the same 127 early allowances. Across 14 bits they flag 975 and 989. The first extra one is 3,060. Its split at address 18 loses two."
    if study == 122:
        d = dict(rows)
        assert d[29,7]==[2,26,0,0,-2,-2,-2,-2]
        assert d[59,7]==[0,58,4,1,2,2,2,2]
        assert all(d[b,m][3] for b in (0,1) for m in range(3,9))
        return f"At width 7 each shift adds a missing pair for base 59 and restores one for base 29. The nonnegative cost rule fails on {sum(1-r[3] for _,r in rows)} early windows."
    if study == 146:
        bad = {k for k,r in data.items() if r[2]}
        guess = {k for k,r in data.items() if r[0]}
        assert len(bad)==127 and all(r[2] in (0,2) and r[2]==2*r[3] for r in data.values())
        assert guess-bad=={59,590,955,1083,1979} and bad-guess=={29,1012,1053,2036}
        return "The two stripes make five false alarms and miss four losses. The first miss is 29. Exactly 127 allowances lose two roots and the other 1,922, including 0 and 1, are full."
    raise ValueError(study)
