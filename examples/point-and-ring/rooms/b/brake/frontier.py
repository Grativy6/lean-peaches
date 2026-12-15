"""Price of a permitted outward shift for the width-one drag family.
Use 90 percent conversion and no leakage. See tradeoff.md for monotonicity.
"""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"outer"))
from arith import I,pi,require,exp


def amount(r):
    q=r*r
    return (q/4-1)*49*exp(q/56)/(64*(2*q/7-1))


def max_credit(A):
    return I(".9")*pi*(A/9-A**2/8)


def test():
    for r in ("2.005","2.01","2.02","2.03","2.04","2.045","2.05"):
        a=amount(I(r))
        if a>I(".2"):
            a=I(".2")
        else:
            require(a<I(".2"),"dose")
        print("max radius",r,"dose",a.show(8),"limiting credit",max_credit(a).show(9))
    d=I(4)/9-(I(16)/81-I(".4")/pi).sqrt()
    require(I(0)<d<I(".2"),"minimum dose")
    lo,hi=I(2),I("2.05")
    for _ in range(37):
        mid=(lo+hi)/2
        if amount(mid)<d:
            lo=mid
        else:
            require(amount(mid)>d,"precision")
            hi=mid
    require(max_credit(amount(lo))<I(".045")<max_credit(amount(hi)),"charge crossing")
    print("0.045 target lower limit dose",d.show(11),
          "outward shift",(I.raw(lo.a,hi.b)-2).show(10))
    # For every A<=1/5 the initial rate per unit dose is greatest.
    require(I(1)/5 < I(8)/27,"decrease")
    require(max_credit(I(".2"))>I(".045"),"feasible")
    # Matched endpoint under smooth uniform damping and ideal conversion.
    j=pi/(128*I("1.005")**2)
    print("uniform ideal, half-energy factor by time .005, effective at least",j.show(10))


if __name__=="__main__":
    test()
