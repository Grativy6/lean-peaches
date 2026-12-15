"""Independent numerical checks, using original Gaussian widths for the
five limiting profiles and direct time integration for the charge."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from math import comb, exp, factorial, isclose, sqrt
from pathlib import Path
import sys

from upper import rows,witness
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"shared"))
from physical_check import evaluate

getcontext().prec=280


def check(ok,label):
    if not ok:
        raise ArithmeticError(label)


def dec(x):
    return D(x.numerator)/x.denominator


def gaussian(row):
    """Exact Vandermonde matching of the displayed moments. Then normalize
    with the exact energy pairing at time one before rounding."""
    n=len(row)
    x=[Q(2*i+1-n,10**14) for i in range(n)]
    w=[]
    for i,u in enumerate(x):
        # Lagrange polynomial L_i in increasing powers.
        a=[Q(1)]
        for j,v in enumerate(x):
            if i!=j:
                a=[(b-v*c)/(u-v) for b,c in zip([0]+a,a+[0])]
        w.append(sum(b*c for b,c in zip(a,row)))
    for k,target in enumerate(row):
        check(sum(b*u**k for b,u in zip(w,x))==target,"moments")
    widths=[(2+6*u)/(1-u) for u in x]
    coeff=[b/(1-u)**2 for b,u in zip(w,x)]
    check(min(widths)>0,"positive widths")
    energy=64*sum(c*d/(a+b+4)**2 for a,c in zip(widths,coeff) for b,d in zip(widths,coeff))
    root=dec(energy).sqrt()
    return [(dec(a),dec(c)/root) for a,c in zip(widths,coeff)]


def actual(mix,t,r,deriv=False):
    out=D(0)
    for a,C in mix:
        s=a+2*t
        out+=C/s**2*(-r*r/s).exp()*(1-2*r*r/s if deriv else r)
    return out


def limiting_ratio(row,t,r):
    # Expand the observation by the binomial formula instead of the
    # interval checker's differential recurrence.
    p=(3-t)/(1+t)
    k=2*r*r/(1+t)**2
    def entry(i):
        return sum(comb(i+1,m+1)*((-p)**(i-m) if i>m else D(1))*k**m/D(factorial(m))
                   for m in range(i+1))
    size=sum((i+1)*v*v for i,v in enumerate(row))
    return sum(D(v)*entry(i) for i,v in enumerate(row))/D(size).sqrt()


def physical():
    ref=[(D(2),D(1))]
    for i,row in enumerate(rows):
        mixture=gaussian(row)
        diffs=[]
        for t,r in [("1.75","1.9291"),("1.75","1.75"),("1","1.25"),("3","4.25")]:
            t,r=D(t),D(r)
            ratio=actual(mixture,t,r)/actual(ref,t,r)
            diffs.append(abs(ratio-limiting_ratio(row,t,r)))
        check(max(diffs)<D("1e-18"),"physical velocity")
        if not i:
            d=actual(mixture,D(3),D(3),True)
            check(d>0,"growing at 3")
            print("row 1 derivative at 3",f"{d:.12E}")
        else:
            inner=D(["0","1.60513","1","1.3611","1.4708"][i])
            outer=D(witness[i])
            gap=abs(actual(mixture,D(3),outer))-abs(actual(mixture,D(3),inner))
            check(gap>0,"external comparison")
            print("row",i+1,"outer excess over chosen interior point",f"{gap:.9E}")
        print("  max absolute discrepancy of four velocity ratios",f"{max(diffs):.2E}")


def spots():
    J=evaluate(2.,2.,.5,1.,0.,1.75,16)[0]
    check(isclose(J,.03729135550661,abs_tol=1e-13),"credit")
    print("integrated credit",f"{J:.13f}")
    for r,j,h in [(1.75,1/32,.00075),(1.9291,J,.0009341)]:
        v=r*exp(-r*r/5.5)/5.5**2
        print("radius",r,"nominal",f"{v:.12f}","low report",f"{v-h/sqrt(j):.12f}",
              "low compatible truth",f"{v-2*h/sqrt(j):.12f}")
    low=(.00075/.0009342)**2
    high=(.00075/.0009341)**2
    print("fraction-of-charge threshold",f"{low:.10f}",f"{high:.10f}")
    print("h=.00075 with r=1.9291 spends",f"{J*high:.12f}")


if __name__=="__main__":
    spots()
    physical()
