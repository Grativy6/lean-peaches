"""Verify the shape of the optimum. Imports the integer bounds in verify_layout.py."""
from collections import Counter
from fractions import Fraction as Q
from math import prod
from verify_layout import (M, S, CIRCLE, FIXED, SIGNS, chord, lower_chord, upper_chord,
                           patterns, reject, require, up)

HALF = CIRCLE//2


class I:
    """Closed real intervals whose endpoints are integers divided by S."""
    __slots__ = ("lo", "hi")

    def __init__(self, a, b):
        require(a <= b, (a,b))
        self.lo, self.hi = a, b

    def __add__(self, other):
        if isinstance(other, int):
            return I(self.lo+S*other,self.hi+S*other)
        return I(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            a, b = self.lo*other, self.hi*other
            return I(min(a,b), max(a,b))
        corners = (self.lo*other.lo, self.hi*other.lo, self.lo*other.hi, self.hi*other.hi)
        return I(min(corners)//S, up(max(corners), S))

    __rmul__ = __mul__

    def inv(self):
        require(self.lo>0,"reciprocal requires a positive lower bound")
        return I(S*S//self.hi, up(S*S,self.lo))

    def __repr__(self):
        return f"[{self.lo},{self.hi}]/{S}"


def degrees(a,b=None):
    return (Q(a)*M//60, up(Q(a if b is None else b)*M,60))


def cosine(k):
    # 2 cos(pi*k/CIRCLE) for 0 <= k <= CIRCLE is decreasing.
    lo, hi = chord(abs(HALF-k))
    return (lo,hi) if k <= HALF else (-hi,-lo)


def factor(x,y):
    """Length, first and second log derivatives with respect to x-y in radians."""
    lo, hi = x[0]-y[1], x[1]-y[0]
    if hi < 0:
        lo += CIRCLE
        hi += CIRCLE
    require(0 < lo <= hi < CIRCLE, (x,y))
    length = I(lower_chord(lo,hi),upper_chord(lo,hi))
    inv = length.inv()
    slope = I(cosine(hi)[0],cosine(lo)[1]) * I(S//2,S//2) * inv
    return length, slope, -(inv*inv)


def geometry(s, ds, cap):
    nodes = [(c,c) for c in FIXED]+[(2*i*M+a, 2*i*M+b) for i,(a,b) in enumerate(ds)]
    at = (-s[1],-s[0])
    around = [factor(at,node) for node in nodes]
    terms = []
    if cap:
        terms.append((cap*prod(m[0] for m in around),
                      [(9,i,z[1],z[2]) for i,z in enumerate(around)]))
    for i,x in enumerate(nodes):
        factors = [(j,factor(x,y)) for j,y in enumerate(nodes) if i!=j]
        p = prod(t[0] for j,t in enumerate(around) if i!=j)
        w = p*prod(t[0] for _,t in factors).inv()
        log = [(9,j,t[1],t[2]) for j,t in enumerate(around) if i!=j]
        log += [(i,j,-t[1],-t[2]) for j,t in factors]
        terms.append((w,log))
    return terms


def derivatives(terms, direction):
    # Direction consists of three probe speeds and the speed of s, with target -s.
    rates = (0,)*6+tuple(direction[:3])+(-direction[3],)
    first = second = I(0,0)
    for val,factors in terms:
        u = v = I(0,0)
        for i,j,x,y in factors:
            a = rates[i]-rates[j]
            if a:
                u += a*x
                v += (a*a)*y
        first += val*u
        second += val*(u*u+v)
    return first,second


DS = (0,0,0,1)
DD = (1,1,1,0)
AXES = ((1,0,0,0),(0,1,0,0),(0,0,1,0))


def split(pair, n):
    lo,hi = pair
    endpoints = [lo+i*(hi-lo)//n for i in range(n+1)]
    return list(zip(endpoints,endpoints[1:]))

# Scores are in units of e. All angle intervals are in integer ticks.
SD = degrees('31.957930479','31.957930499')
DDOM = degrees('19.395303287','19.395303377')


def inside(box, width, gap, cap):
    if gap != (0,2,4):
        return False
    for a,b in ([(19,20),(40,41)] if cap==5 else [(29,31)]):
        if all(i*2*M+a*M//60 <= x and x+width <= i*2*M+b*M//60 for i,x in enumerate(box)):
            return True
    return False


def exclude_boxes(cap, threshold, depth=23):
    """Outside the small boxes the score strictly exceeds threshold at one target."""
    roots = list(patterns())
    require(len(roots)==7, "gap orbits")
    for gap in roots:
        pending = [(tuple(x*M for x in gap), 0)]
        leaves = Counter()
        local = Counter()
        while pending:
            box,k = pending.pop()
            width = M>>k
            if inside(box,width,gap,cap):
                local[k] += 1
                continue
            if reject(box,width,gap,threshold,cap):
                leaves[k] += 1
                continue
            require(k < depth and width%2==0, ("not proved",gap,k,box))
            half = width//2
            for u,v,w in SIGNS:
                pending.append(((box[0]+u*half,box[1]+v*half,box[2]+w*half),k+1))
        require(sum(n*8**(depth-i) for i,n in (leaves+local).items())==8**depth,"coverage")
        print("cap",cap,"sectors",gap,"outside",sum(leaves.values()),"inside",sum(local.values()),
              "depth",max(leaves+local))


def curvature(cap, s, d):
    """At the winning target, prove strict gradient order even for unequal offsets."""
    terms = geometry(s,[d]*3,cap)
    grads = [derivatives(terms, direction)[0] for direction in AXES]
    require(grads[0].lo>grads[1].hi and grads[1].lo>grads[2].hi, grads)
    second = derivatives(terms,DD)[1]
    require(second.lo>0, second)
    print("cap",cap,"offset partials",grads,"equal-offset curvature",second)


def tight_pair(s,d):
    """Opposite signs on opposing faces. Mixed derivative controls all of each face."""
    def data(s,d):
        return geometry(s,[d]*3,5)

    terms = data(s,d)
    ds,ss = derivatives(terms,DS)
    dd,qq = derivatives(terms,DD)
    cross = derivatives(terms,(1,1,1,1))[1]-ss-qq
    require(cross.hi<0 and ss.hi<0 and qq.lo>0, (cross,ss,qq))
    print("twice mixed derivative",cross)
    corners = []
    for j in (0,1):
        terms = data([s[j]]*2,[d[j]]*2)
        other = data([s[j]]*2,[d[1-j]]*2)
        corners.append((derivatives(terms,DD)[0],derivatives(other,DS)[0]))
    (dl,sl),(dh,sh) = corners
    require(dl.hi<0 and dh.lo>0 and sl.lo>0 and sh.hi<0,corners)
    print("face extrema (low d, low s), (high d, high s)",corners)
    mid = data([sum(s)//2]*2,[sum(d)//2]*2)
    value = sum(v for v,_ in mid)
    # Radian distance is at most 8 ticks per full-turn denominator.
    slack = up(8*((s[1]-s[0])*max(-ds.lo,ds.hi)+(d[1]-d[0])*max(-dd.lo,dd.hi)), CIRCLE)
    require(value.lo-slack > 24560927335310*1000 and
            value.hi+slack < 24560927335340*1000, (value,slack))
    print("s ticks",s,"d ticks",d,"value",value,"slack units",slack)


def peak(d):
    """For the candidate d, exclude the rest of the circle and bound the target curvature."""
    radius = degrees(28,36)
    hi = max(derivatives(geometry(s,[d]*3,5),DS)[1].hi for s in split(radius,32))
    require(hi<0,hi)
    print("target second derivative upper on [28,36] degrees",hi)
    nodes = [(x,x) for x in FIXED]+[(x+d[0],x+d[1]) for x in (0,2*M,4*M)]
    denom = [prod(lower_chord(a-h,b-l) for j,(l,h) in enumerate(nodes) if i!=j)
             for i,(a,b) in enumerate(nodes)]
    require(min(denom)>0,"distinct")
    # Target is -s. The layout has period 120 degrees.
    remaining = [(0,radius[0]),(radius[1],2*M)]
    count = top = 0
    while remaining:
        a,b = remaining.pop()
        nums = [upper_chord(a+l,b+h) for l,h in nodes]
        count += 1
        whole = sum(up(S*prod(nums[:j]+nums[j+1:]),denom[j]) for j in range(9))
        whole += 5*up(prod(nums),S**8)
        if whole < 245609*10**11:
            top = max(top,whole)
            continue
        require(b-a>1,(a,b))
        mid = (a+b)//2
        remaining.extend([(a,mid),(mid,b)])
    print("target exclusion outside [28,36] degrees",count,"cells, upper",top)


if __name__ == "__main__":
    print("Scale",S,"ticks per sector",M,"curvatures use radians")
    curvature(0,degrees(30),degrees(29,31))
    exclude_boxes(0,4642735*10**9)
    tight_pair(SD,DDOM)
    curvature(5,SD,degrees(19,20))
    peak(DDOM)
    exclude_boxes(5,24560928*10**9)
    print("All region and saddle checks passed.")
