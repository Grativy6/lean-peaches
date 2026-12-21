"""Exact path enumeration. No empirical values are used in the clock tests."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
import sys

def point(bits):
    ticks = [i for i, x in enumerate(bits,1) if x]
    return (ticks[-1] if ticks else 0, len(ticks))

def check():
    n = 16
    paths = Counter()
    # Each binary history of 17 gaps gets a unit of common baseline mass.
    # The extra component contributes another 2^17 units in total.
    # In the j mode its last change is forced at gap j. In beat mode,
    # it changes precisely on odd gaps.
    total = 2**(n+2)
    modes = ['fair',0,1,8,16,17,'beat']
    at = {key:Counter() for key in modes}
    back = {key:Counter() for key in modes}
    seen = {key:Counter() for key in modes}
    for word in product((0,1),repeat=n+1):
        start = point(word[:-1])
        later = point(word)
        paths[start] += 1
        for j in modes:
            if j=='fair':
                extra=1
            elif j=='beat':
                extra=2**(n+1) if word==(1,0)*8+(1,) else 0
            else:
                extra=2**(n+1-max(j-1,0)) if later[0]==j else 0
            at[j][start] += 1+extra
            back[j][later] += 1+extra
            if word[-1]:
                seen[j][start] += 1+extra
    assert len(paths)==137
    for j in modes:
        assert sum(at[j].values())==sum(back[j].values())==total
        assert len(at[j])==137 and min(at[j].values())>0
        assert all(at[j][r,f]==at[j][r,r+1-f] for r,f in at[j] if r)
        assert all(at[j][p]-back[j][p]==seen[j][p] for p in paths)
        for f in range(n+1):
            assert sum(w for (r,c),w in seen[j].items() if c==f)==back[j][n+1,f+1]
        uniform = all(a*sum(paths.values())==paths[p]*sum(seen[j].values()) for p,a in seen[j].items())
        assert uniform == (j!='beat')
        print(j,'next change', F(sum(seen[j].values()),total),'quiet',F(at[j][0,0],total),
              'past conditional on change is fair',uniform)
    assert at['fair']==at[17] and back['fair']!=back[17]
    # Stress the normalization and column sums for every single stopping row.
    tests=0
    for n in range(25):
        for j in range(n+2):
            def w(t,r):
                return F(1,2**t) if t<j else F(int(r==j),2**max(j-1,0))
            for t in [n,n+1]:
                assert sum(w(t,r)*2**max(r-1,0) for r in range(t+1))==1
            for i in range(n+1):
                def masks(r):
                    if r*i==0:
                        return int(r==i)
                    return comb(r-1,i-1)
                assert sum(masks(r)*(w(n,r)-w(n+1,r)) for r in range(n+1))==comb(n,i)*w(n+1,n+1)
                tests+=1
    print('PASS',2**17,'histories in each of',len(modes),'models and',tests,'individual flow balances.')

def compare():
    # After the structural tests, use one quoted standard uncertainty.
    low,high = F(35999156,10**9),F(35999198,10**9)
    grid = 65536
    need = []
    for m in range(grid+1):
        q = F(m,grid)
        if q<low:
            x = (low-q)/(1-q)
        elif q>high:
            x = (q-high)/q
        else:
            x = 0
        need.append(x)
    x = min(need)
    assert x == F(470093,123392578125) and need.index(x)==2359 and need.count(x)==1
    assert 1+sum(2**(t-1) for t in [2,3,5,6,9,12])==2359
    assert (1-x)*F(2359,65536)+x==low
    print('Separate post hoc control over all 65,537 numerators:',x,'or',float(10**6*x),'ppm.')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    check()
    if '--compare' in sys.argv:
        compare()
