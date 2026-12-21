"""Exact independent controls. Run with Python 3.11+ and no third-party packages."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import comb

# Comparison inputs only. The clocks and their weights use neither number.
Q = F('0.0072973525643')
U = F('0.0000000000011')
CENTER = F('0.035999177')
UNC = F('0.000000021')
LO, HI = CENTER - UNC, CENTER + UNC
W = 2**16


def first_grid(lo, hi):
    for bits in range(50):
        d = 2**bits
        m = (lo.numerator*d+lo.denominator-1)//lo.denominator
        if F(m,d) <= hi:
            return bits, m
    raise RuntimeError('grid search exceeded its finite bound')


def band_hits(lo, hi):
    for d in range(1,W+1):
        small = (lo.numerator*d+lo.denominator-1)//lo.denominator
        large = hi.numerator*d//hi.denominator
        for m in range(small,large+1):
            yield (m,d-m)


def histories():
    groups = Counter()
    for h in product((0,1),repeat=16):
        word = h+(0,)
        changes = [i for i in range(1,17) if word[i-1]!=word[i]]
        groups[(changes[-1] if changes else 0,len(changes))] += 1
    assert sum(groups.values())==W and len(groups)==137
    for (r,f),count in groups.items():
        assert count==(comb(r-1,f-1) if r else 1)
    assert sum(v for (r,f),v in groups.items() if r==f)==17
    assert [sum(v for (r,_),v in groups.items() if r==i) for i in range(17)] == [1]+[2**i for i in range(16)]
    return groups


def smallest_selections(groups,hits):
    # Three states per cell: outside, selected no, selected yes.
    # The two selected sides are disjoint. No feasible numerator or
    # complement is a single cell. So for up to six cells each side
    # must contain 2, 3 or 4 cells. Enumerate the weight multisets and
    # restore exact multiplicity by choosing the actual labeled cells.
    inventory = Counter(groups.values())
    assert not any(y in inventory or n in inventory for y,n in hits)
    target = {v for p in hits for v in p}
    choices = defaultdict(list)
    for size in range(2,5):
        for v in combinations_with_replacement(sorted(inventory),size):
            if sum(v) in target and Counter(v)<=inventory:
                choices[sum(v)].append(Counter(v))
    answer = Counter()
    for y,n in hits:
        for yes in choices[y]:
            for no in choices[n]:
                total = yes+no
                size = total.total()
                if size>6 or not total<=inventory:
                    continue
                ways = 1
                for w in total:
                    ways *= comb(inventory[w],yes[w])*comb(inventory[w]-yes[w],no[w])
                answer[(size,y,y+n)]+=ways
    return answer


def check():
    groups=histories()
    hits=list(band_hits(LO,HI))
    assert hits[0]==(176,4713)
    assert first_grid(LO,HI)==(23,301983)
    assert not any(y+n in (137,W,W-17) for y,n in hits)
    assert (167*250+1==9*4639 and F(167,4639)<LO<HI<F(9,250))
    # Compare using the directly tabulated alpha instead as a rounding control.
    altLo,altHi=1/(Q+U)-137,1/(Q-U)-137
    assert first_grid(altLo,altHi)==(23,301983)
    assert next(band_hits(altLo,altHi))==hits[0]
    assert all((LO<=F(y,d)<=HI and altLo<=F(y,d)<=altHi)
               for y,d in [(176,4889),(343,9528)])
    counts=smallest_selections(groups,hits)
    assert counts and min(k[0] for k in counts)==6
    print('17 turns, fixed binary endpoint:',W,'histories and',len(groups),'clock pairs.')
    print('Diagonal mass 17. Normalized inverse candidate',float(F(137*W,W-17)))
    print('Direct tail measured in histories:',float(LO*W),'through',float(HI*W))
    print('First binary grid in band',first_grid(LO,HI))
    print('All in-band positive numerator/denominator pairs through 65536:',len(hits))
    assert counts=={(6,176,4889):720,(6,343,9528):540}
    print('Eligible six-cell selections (cells, yes count, retained count):',dict(counts))
    for yes,no,parts in [
        ([(12,2),(12,4)],[(7,3),(12,5),(16,5),(15,7)],(176,4889)),
        ([(14,2),(12,5)],[(7,4),(16,5),(16,12),(16,8)],(343,9528))]:
        assert len(set(yes+no))==6
        assert (sum(groups[p] for p in yes),sum(groups[p] for p in yes+no))==parts
        print('Selected total',parts,'gives',float(137+F(*parts)))
    carryLo,carryHi=altLo-(Q+U),altHi-(Q-U)
    assert next(band_hits(carryLo,carryHi))==(239,8327-239)
    assert first_grid(carryLo,carryHi)==(24,481537)
    assert 1881<carryLo*W<carryHi*W<1882
    assert groups[14,7]+groups[12,4]==1881
    assert 239*W-1881*8327==17
    print('Earlier two-pulse carry measured in histories:',float(carryLo*W),'through',float(carryHi*W))
    print('239 * 65536 - 1881 * 8327 = 17')
    print('All comparisons passed.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    check()
