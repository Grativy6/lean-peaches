"""Integer enclosures for nine-probe error, including arbitrary placements of the last three.

Run python3 -B verify_layout.py. No dependencies, files or network needed.
All comparisons below use integers and directed rounding. Floats are for display only.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import prod

S = 10**15                       # value units per 1
M = 60000 * 2**24                 # angle ticks per 60 degrees
CIRCLE = 6*M
FIXED = tuple(i*M for i in range(6))
SIGNS = tuple(product((0, 1), repeat=3))


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def up(a, b):
    return -(-a//b)


def atan_bounds(q):
    lo = sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(16))
    return lo, lo + Q(1, 33*q**33)


a, b = atan_bounds(5)
c, d = atan_bounds(239)
PI_LO = int(S*(16*a-4*d))
PI_HI = int(S*(16*b-4*c))+1
require(3*S < PI_LO <= PI_HI < 4*S, "pi")


@lru_cache(maxsize=131072)
def chord(k):
    """Enclose 2*sin(pi*k/CIRCLE) on the first half-turn in units of S."""
    require(0 <= k <= CIRCLE//2, k)
    if k == 0 or k == CIRCLE//2:
        return (0, 0) if k == 0 else (2*S, 2*S)
    t = lo = k*PI_LO//CIRCLE
    u = hi = up(k*PI_HI, CIRCLE)
    a, b = t*t//S, up(u*u, S)
    # Consecutive alternating partial sums, degrees 19 and 21.
    for i in range(1, 11):
        div = S*(2*i)*(2*i+1)
        t, u = t*a//div, up(u*b, div)
        if i % 2:
            lo -= u
            hi -= t
        else:
            if i != 10:
                lo += t
            hi += u
    return max(0, 2*lo), min(2*S, 2*hi)


def distance(x):
    return abs((x+3*M) % CIRCLE-3*M)


def lower_chord(x, y):
    """Minimum distance to 1 on the whole arc [x,y]."""
    if x//CIRCLE != y//CIRCLE:
        return 0
    return chord(min(distance(x), distance(y)))[0]


def upper_chord(x, y):
    if (x+3*M)//CIRCLE != (y+3*M)//CIRCLE:
        return 2*S
    return chord(max(distance(x), distance(y)))[1]


def placement(degrees):
    start = Q(degrees)*M/60
    require(start.denominator == 1 and 0 < start < M, degrees)
    return FIXED+tuple(int(start)+j*2*M for j in range(3))


def numerators(points, r, width, bound):
    return [bound(r-x, r+width-x) for x in points]


def denominators(points, bound):
    return [prod(bound(x-y, x-y) for j, y in enumerate(points) if i != j)
            for i, x in enumerate(points)]


def error_at(ds, den, rounding):
    """Products for P and the Lagrange cardinals. Units of S."""
    wave = rounding(prod(ds), S**8)
    noise = sum(rounding(S*prod(ds[:j]+ds[j+1:]), d) for j,d in enumerate(den))
    return noise, wave


def fixed_check(degrees, low, high, cap=5):
    """Enclose the global maximum for a fixed threefold rotation."""
    points = placement(degrees)
    dn = denominators(points, lower_chord)
    upden = denominators(points, upper_chord)
    require(min(dn) > 0, "distinct points")
    intervals = [(0, M), (M, M)]
    top = lower = seen = 0
    where = None
    while intervals:
        r, width = intervals.pop()
        seen += 1
        ds = numerators(points, r, width, upper_chord)
        l, f = error_at(ds, dn, up)
        if l+cap*f < high:
            top = max(top, l+cap*f)
            continue
        mid = r+width//2
        l, f = error_at(numerators(points, mid, 0, lower_chord), upden, int.__floordiv__)
        if l+cap*f > lower:
            lower, where = l+cap*f, mid
        require(lower < high and width > 1 and width%2 == 0, (degrees, high, lower, where))
        intervals.extend([(r,width//2), (mid,width//2)])
    require(low <= lower <= top < high, (degrees,low,lower,top,high))
    print("offset", degrees, "degrees  lower", lower, "upper", top,
          "witness tick", where, "cells", seen, flush=True)
    return lower, top


def patterns():
    """All triples of the six gaps modulo rotation, reflection and reordering."""
    for entry in combinations_with_replacement(range(6),3):
        equivalents = (tuple(sorted((s*x+j) % 6 for x in entry))
                       for s in (1,-1) for j in range(6))
        if entry == min(equivalents):
            yield entry


@lru_cache(maxsize=32768)
def against_old(a, w):
    return tuple(upper_chord(a-i, a+w-i) for i in FIXED)


@lru_cache(maxsize=8192)
def target(t):
    # Exact six-grid product at t is |z(t)^6-1|.
    return (lower_chord(6*t, 6*t),
            tuple(upper_chord(t-i, t-i) for i in FIXED))


def lower_scores(box, width, gap, guide):
    """Lower bounds on both losses at the same targets for every placement in a box."""
    e, f, g = box
    pe, pf, pg = [against_old(x,width) for x in box]
    base = [6*u*v*w for u,v,w in zip(pe,pf,pg)]
    ef, fg, ge = [upper_chord(z-width,z+width) for z in (e-f,f-g,g-e)]
    E = upper_chord(6*e,6*(e+width))*ef*ge
    F = upper_chord(6*f,6*(f+width))*fg*ef
    G = upper_chord(6*g,6*(g+width))*ge*fg
    # Test positions are suggestions only. A poor choice merely causes
    # more subdivisions. Every rejection needs a strict integer certificate.
    if gap == (0,2,4):
        offset = (e+f+g-6*M)*2+3*width
        r = M//2 + (offset-3*M)*guide//6000
        r = ((r+M//20000)//(M//10000))*(M//10000)
        positions = (r+M,r+3*M,r+5*M)
    else:
        positions = (i+M//2 for i in FIXED)
    for t in positions:
        a, old = target(t)
        x = lower_chord(t-e-width,t-e)
        y = lower_chord(t-f-width,t-f)
        z = lower_chord(t-g-width,t-g)
        poly = a*x*y*z
        val = (S*a*y*z)//E + (S*a*z*x)//F + (S*a*x*y)//G
        val += sum((S*poly)//(b*c) for b,c in zip(base,old))
        yield val, poly//(S**3)


def reject(box, width, gap, threshold, cap):
    return any(noise+cap*wave > threshold for noise,wave in lower_scores(box,width,gap,185))


def all_layouts(threshold, cap=5, depth=23):
    roots = list(patterns())
    require(len(roots) == 7, "symmetries")
    for gap in roots:
        pending = [(tuple(x*M for x in gap), 0)]
        leaves = Counter()
        while pending:
            box,k = pending.pop()
            width = M>>k
            if reject(box, width, gap, threshold, cap):
                leaves[k] += 1
                continue
            require(k < depth and width%2 == 0, ("not proved",gap,k,box))
            half = width//2
            for u,v,w in SIGNS:
                pending.append(((box[0]+u*half,box[1]+v*half,box[2]+w*half),k+1))
        require(sum(n*8**(depth-i) for i,n in leaves.items()) == 8**depth,"coverage")
        print("sectors",gap,"leaves",sum(leaves.values()),"depth",max(leaves),flush=True)
    print("all placements above", threshold, flush=True)


if __name__ == "__main__":
    print("Scale", S, "ticks per sector", M, "pi", PI_LO, PI_HI)
    fixed_check("19.4", 2456092740*10**7,24560928*10**9)
    fixed_check("20", 24562049*10**9,2456205*10**10)
    all_layouts(245609*10**11)
