"""Enclose the global price by the tangent of a convex function.

Run python3 -B price.py. Only rational arithmetic enters the certificates.
The proof that this function is the correct lower bound is in argument.md.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"frame"))
from tilt import PI    # Machin identity and alternating remainders, exact fractions


def check(b, msg):
    if not b:
        raise ArithmeticError(msg)


def box(x):
    return x if isinstance(x, I) else I(x)


class I:
    """Closed rational intervals, with optional outward decimal rounding."""
    def __init__(self, a, b=None):
        self.lo, self.hi = Q(a), Q(b if b is not None else a)
        check(self.lo <= self.hi, "reversed")

    def __add__(self, y):
        y = box(y)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self+(-box(y))

    def __rsub__(self, y):
        return box(y)+(-self)

    def __mul__(self, y):
        y = box(y)
        ends = [a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(min(ends),max(ends))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = box(y)
        check(y.lo > 0, "denominator")
        return self*I(1/y.hi,1/y.lo)

    def __rtruediv__(self, y):
        return box(y)/self

    def __pow__(self, n):
        check(isinstance(n,int) and n>=0 and self.lo>=0, "power")
        return I(self.lo**n, self.hi**n)

    def round_out(self, places=25):
        k=10**places
        return I(Q((k*self.lo)//1,k),Q(-((-k*self.hi)//1),k))

    def size(self):
        return max(abs(self.lo),abs(self.hi))


def show(x, places=12):
    k=10**places
    line=x.round_out(places)
    def fmt(y):
        z=int(abs(y)*k)
        return ("-" if y<0 else "")+f"{z//k}.{z%k:0{places}d}"
    return "["+fmt(line.lo)+", "+fmt(line.hi)+"]"


def trig(x, odd):
    check(0<=x.lo<=x.hi<=2, "Taylor range")
    total=sum((-1)**j*x**(2*j+odd)/factorial(2*j+odd) for j in range(18))
    # The first omitted term is positive. Subsequent magnitudes decrease.
    err=x.hi**(36+odd)/factorial(36+odd)
    return (total+I(0,err)).round_out()


def cube_floor(x):
    a,b=0,1
    while b**3 <= x:
        b*=2
    while a+1 < b:
        t=(a+b)//2
        if t**3<=x:
            a=t
        else:
            b=t
    check(a**3<=x<(a+1)**3,"integer cube root")
    return a


def two_thirds(t):
    check(t.lo>0, "positive argument")
    k=10**24
    return I(Q(cube_floor(t.lo**2*k**3),k), Q(cube_floor(t.hi**2*k**3)+1,k))


pi=I(*PI).round_out()


def price(x,d,buy):
    """Angles x and d in radians, input intervals, no rounding to floats."""
    check(x.lo>0 and d.lo>0 and (x+4*d).hi<pi.lo/4, "angle range")
    angles = [3*x, x, pi/3-x, pi/3+x]
    c, slope = I(0), I(0)
    for a,k,r in zip(angles,(1,3,3,3),(3,1,-1,1)):
        s,u=trig(a,1),trig(a,0)
        w=two_thirds(1/(k*s))
        c+=w
        slope+=w*r*u/s
    s,u=trig(x+4*d,1),trig(x+4*d,0)
    w=2*c**3/(u-s)**2
    q=(u+s)/(u-s)
    fx=2*w*(q-slope/c)
    fd=8*w*q
    if buy:
        return w+Q(1,100)/d**2,fx,fd-Q(1,50)/d**3
    return w,fx,I(0)


def certificate(x,d,buy,lo,hi):
    val,dx,dd=price(x,d,buy)
    # For every feasible point, both absolute coordinate changes are < 1.
    # The free branch has only one variable. Convexity gives a global bound.
    opt=I(val.lo-dx.size()-dd.size(),val.hi)
    check(Q(lo)<opt.lo and opt.hi<Q(hi), "tangent missed interval")
    print("pay" if buy else "keep", "trial degrees",show(180*x/pi,8), show(180*d/pi,8))
    print("  tangent slopes",show(dx),show(dd))
    print("  global infimum",show(opt))


def main():
    prior=pi/36
    paid=I("0.017329598317330032")
    check(paid.hi<prior.lo,"purchased angle improves prior")
    certificate(I("0.17988692384887608"),prior,False,
                "1110.35680837","1110.35680838")
    certificate(I("0.26880747338543065"),paid,True,
                "263.72888005","263.72888006")
    # Include a fixture exactly at 15 degrees and reference bound of one degree.
    fixed=price(pi/12,pi/180,True)[0]
    check(fixed.hi < 264 and fixed.lo>Q("263.94"),"simple fixture")
    print("15 degrees, 1 degree, ideal split",show(fixed))
    print("All interval endpoints are outward rounded. Equality is insufficient.")


if __name__=="__main__":
    main()
