"""Independently check directed cycles against finite potential synthesis.
Also check controls for an end time changed with the raw readings fixed.
"""
from fractions import Fraction as Q
from itertools import permutations
from math import prod
from check import loop


def interpolate(times,f):
    # F(t) = sum c_i/(2*(a_i+2*t)). Lagrange interpolation followed
    # by partial fractions of the common-denominator numerator.
    widths=range(1,len(times)+1)
    def p(x):
        return sum(2*f[t]*prod(i+2*t for i in widths)*
                   prod(Q(x-2*s,2*t-2*s) for s in times if s!=t) for t in times)
    c={i:Q(p(-i),prod(j-i for j in widths if j!=i)) for i in widths}
    for t in times:
        assert sum(c[i]/(2*(i+2*t)) for i in widths)==f[t]
    return c


def verify():
    times=(0,1,3,7)
    pairs=list(permutations(times,2))
    seen=set()
    closed=0
    for mask in range(1<<len(pairs)):
        turns=[edge for j,edge in enumerate(pairs) if mask&(1<<j)]
        for take in range(8):
            press=[t for j,t in enumerate(times[:-1]) if take&(1<<j)]
            directed=loop(press,turns)
            # Independent relaxation on paths of at most k edges.
            levels=dict.fromkeys(times,0)
            for _ in times:
                old=levels.copy()
                for t in press:
                    b=1+2*t
                    levels[b]=max(levels[b],old[t]+1)
                for a,b in turns:
                    levels[a]=max(levels[a],old[b])
            assert directed==(levels!=old)
            if directed:
                closed+=1
                continue
            assert all(levels[t]<levels[1+2*t] for t in press)
            assert all(levels[b]<=levels[a] for a,b in turns)
            key=tuple(levels.values())
            if key not in seen:
                interpolate(times,levels)
                seen.add(key)
    print("32768 directed logs, forced",closed,"slack possible",32768-closed)
    print("distinct integer potential tables, all interpolated exactly",len(seen))


def raw():
    # Displayed upper pressure 1/256 and lower turn 1/16, h = duration.
    for h in (Q(1999,1000),Q(2),Q(2001,1000)):
        cap=Q(1,256)
        required=Q(1,16)
        gap=h*cap/2-required**2
        assert (gap>0)-(gap<0)==(h>2)-(h<2)
        print("duration",h,"Cauchy squared slack",gap)
        if h>2:
            # At start s=1 take a slight shrinkage of the ordinary reference.
            c=Q(9999,10000)
            assert c*c/256<cap and c*h/(4*(4+2*h))>required
    for s in (Q(0),Q(1),Q(3,2),Q(1999,1000)):
        width=4-2*s
        assert width>0 and Q(1,4)/(width+2*s)**3==Q(1,256)
        assert 2/((width+2*s)*(width+2*s+4))==Q(1,16)
        assert Q(1)<(width+6)/2<9
        print("duration two, start",s,"initial width",width,"fastest radius squared",5-s)


if __name__=="__main__":
    verify()
    raw()
