"""Finite independent checks of the voting experiment, using integers."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import sys


def cases(n, maximum):
    multiplicity = [1] + [2**i for i in range(n)]
    def place(i, left, assigned):
        if i == len(multiplicity):
            yield tuple(assigned)
            return
        each = multiplicity[i]
        for k in range(1+left//each):
            yield from place(i+1, left-k*each, assigned+[k])
    for x in place(0, maximum, []):
        total = sum(a*b for a,b in zip(x, multiplicity))
        if total:
            yield total, x, multiplicity


def exhaustive():
    count = 0
    releases = 0
    for n in range(1,6):
        size = 2**n
        min_open = None
        min_ends = None
        for d,x,weights in cases(n, 36):
            count += 1
            # Try every uniform withdrawal until one row runs out.
            totals, quiet = [], []
            for step in range(1+min(x)):
                remain = [b*(a-step) for a,b in zip(x,weights)]
                totals.append(sum(remain))
                quiet.append(remain[0])
                assert sum(remain)+size*step==d
                releases += 1
            assert min(totals)==d-size*min(x)
            assert min(quiet)==x[0]-min(x)
            if d%size==1:
                assert min(totals)>=1
            if min(totals)==1:
                assert sum(1 for u in remain if u)>0
                assert remain[0]+remain[1]==1
                if x[0]>=x[1]:
                    assert remain[0]==1
            if d%size==0 and min(totals)>0:
                assert min(totals)>=size
            if min(x)>0 and x[0]>min(x):
                min_open = d if min_open is None else min(min_open,d)
            if x[0] and x[-1]:
                min_ends = d if min_ends is None else min(min_ends,d)
                if d==size//2+1 and n>=2:
                    assert min(x)==0
        assert min_open==size+1 and min_ends==size//2+1
    print('Exhaustive small tables', count, 'and withdrawals', releases)


def completed():
    # All 18 earlier binary decisions followed by a change on gap 19.
    # The additional all-hold history is the only one ending in quiet.
    prefix = Counter()
    rows = Counter()
    for bits in product((0,1),repeat=18):
        prefix[bits[:16]] += 1
        last=max((i for i,v in enumerate(bits[:16],1) if v),default=0)
        rows[last]+=1
    assert len(prefix)==65536 and set(prefix.values())=={4}
    prefix[(0,)*16]+=1
    rows[0]+=1
    assert sum(prefix.values())==262145 and max(prefix.values())==5
    assert list(sorted(rows.values()))==sorted([5]+[4*2**i for i in range(16)])
    print('Observed all 262,145 prefix occurrences at the example deadline.')
    assert F(262144,262145)==2*F(131072,262145)


def compare():
    low,high=F(35999156,10**9),F(35999198,10**9)
    fixed=sum(1 if i==0 else 2**(i-1) for i in [0,2,3,5,6,9,12])
    assert fixed==2359
    target=(low-F(fixed,65536))/(1-F(fixed,65536))
    assert target==F(470093,123392578125)
    light=(1-target)/65536
    assert light==F(241000211,15794250000000)
    assert light.denominator*(light+target)==301172115
    # All possible Yes counts with one spare. For k>=5 the largest
    # value with m<=2359 is too low. For m>=2360 the smallest possible
    # value is already too high at k=1 and increases thereafter.
    assert F(2360,65537)>high
    assert F(5*fixed+1,5*65536+1)<low
    assert F(fixed,65536)<low
    good=[]
    for k in range(1,5):
        d=65536*k+1
        for m in range(65537):
            for y in (0,1):
                if 35999156*d<=10**9*(k*m+y)<=35999198*d:
                    good.append((k,m,y))
    assert good==[(4,2359,1)]
    assert F(1,262145)>target
    print('Separate benchmark control. Only qualifying triple:',good)
    print('Old floor (ppm):',float(10**6*target))
    print('One extra quiet case (ppm):',float(F(10**6,262145)))
    print('Fitted inverse candidate:',float(137+F(9437,262145)))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions')
    exhaustive()
    completed()
    if '--compare' in sys.argv:
        compare()
