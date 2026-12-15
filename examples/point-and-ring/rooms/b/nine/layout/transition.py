"""Integer checks for the transition of the 30-degree layout.
All thresholds are in units of the individual gauge error.
"""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from verify_layout import M, S, SIGNS, patterns, require, lower_scores
from saddle import I, AXES, geometry, derivatives, degrees


def arithmetic():
    # Unique maximum of the ratio is at the smaller stationary root.
    r = isqrt(3*S*S)
    z = I(r,r+1)
    a, b = 25+9*z, 35+11*z
    left, right = 18109810799*10000, 18109810800*10000

    def derivative(t):
        return (b-25)*t*t-(b+5*a)*t+5+a

    require(derivative(I(left,left)).lo>0 and derivative(I(right,right)).hi<0,
            "bracket for kappa")
    t = I(left,right)
    ratio = 2*(a+10*t-b*t*t)*(27*(5*t*t-2*t+1)).inv()
    require(3753350423*10**6 < ratio.lo and ratio.hi < 3753350425*10**6, ratio)
    require((7*S+4*(r+1)) < 3*4642735*10**9,"K")
    print("Scale", S, "kappa", t, "transition", ratio)

    # Remainder bounds for |u| <= 4 degrees, 0.18 <= kappa <= 0.182.
    a, b = Q("0.18"), Q("0.182")
    require((Q(22,7)/45)**2 < Q(1,200), "u^2")
    require(Q(9,2)*(1-b*b) >= Q("4.35"),"cosine ratio coefficient")
    require(16-Q(9,2)*Q("4.35")+Q(27,8)<0,"quadratic term")
    require(Q(27,8)*Q(9,2)-72+Q(54,200)<0,"cubic and quartic")
    require(-2+10*a-4*b*b > -1 and b*(9+b*b)<2, "bracket bounds")
    require(16*9-Q(9,2)-2-25*Q(1,200)-32*Q(1,200)**2>0, "strict remainder")


def locals_check():
    # Three independent d_i in the indicated common two-degree interval.
    for start in range(26,33):
        end = start+2
        offsets = degrees(start,end)
        bounds = [30+k*(30-x) for k in (Q("0.18"),Q("0.182")) for x in (start,end)]
        s = degrees(min(bounds),max(bounds))
        for ratio in (0,4):
            terms = geometry(s,[offsets]*3,ratio)
            x,y,z = [derivatives(terms,axis)[0] for axis in AXES]
            require(x.lo > y.hi and y.lo > z.hi, (offsets,s,x,y,z))
            print("offsets", start, end, "ratio", ratio, "partial gaps",x.lo-y.hi,y.lo-z.hi)


def near(box, width, gap):
    if gap != (0,2,4):
        return False
    rel = tuple(x-2*j*M for j,x in enumerate(box))
    return any(j*M//60 <= min(rel) and max(rel)+width <= (j+2)*M//60 for j in range(26,33))


def exclude(depth=20):
    # Same witness for both end ratios. Interpolation covers every ratio between.
    roots = list(patterns())
    require(len(roots)==7,"gap orbits")
    K = 4642735*10**9
    for gap in roots:
        pending = [(tuple(x*M for x in gap),0)]
        outside, within = Counter(), Counter()
        while pending:
            box,i = pending.pop()
            width = M>>i
            if near(box,width,gap):
                within[i] += 1
                continue
            if any(noise>K and 1000*noise + 3754*wave > 1000*K+4*3754*S
                   for noise,wave in lower_scores(box,width,gap,181)):
                outside[i] += 1
                continue
            require(i < depth and width%2==0, ("unresolved",gap,i,box))
            h = width//2
            for u,v,w in SIGNS:
                pending.append(((box[0]+u*h,box[1]+v*h,box[2]+w*h),i+1))
        require(sum(n*8**(depth-i) for i,n in (outside+within).items())==8**depth, "coverage")
        print(gap, "outside", sum(outside.values()), "inside",sum(within.values()),
              "max depth",max(outside+within))


if __name__ == "__main__":
    arithmetic()
    locals_check()
    exclude()
    print("All transition checks passed.")
