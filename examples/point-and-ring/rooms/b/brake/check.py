"""Rational enclosures for the loaded field and the two efficiency thresholds.
Re-run the previous all-radius lower tests and one-reading ceiling.
"""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"outer"))
from arith import I,Q,exp,pi,qcharge,P,require
import lower, upper


def margin():
    A=I(1)/5
    tau=I(1)/50
    c=I(7)/4
    r=I("1.9291")
    u,v=2+2*c,1+2*c
    ref=r*exp(-r*r/u)/(u*u)
    actual=ref-A*r*exp(-r*r/v)/(v*v)
    noise=I(".00075")
    j=I(".045")
    err=noise/j.sqrt()
    cutoff=I(".02054")
    E=1-128*A/49+16*A*A/9
    require(E<I(".55") and actual-err>cutoff,"reference case")
    ratio=(cutoff-err)/ref/I(".55").sqrt()
    # Exact support bound for this point from outer/lower.py
    p=(3-c)/(1+c)
    z=r*r/(4*(c-1))
    N=P(z*z)*exp(-2*p*z)/(1-p**2)**2
    require(ratio>0 and N-ratio**2<I(".53348"),"shared report")
    floor=pi*(A/(3+4*tau)**2-A*A/8)
    require(I(".9")*floor>j,"stored work")
    print("brake lower bound",floor.show(11),"credit",(I(".9")*floor).show(11))
    print("changed signal",actual.show(12),"energy fraction at 1",E.show())
    print("lowest display",(actual-err).show(11),"cutoff",cutoff.show(5))
    print("threshold projected ratio",ratio.show(),"N - ratio^2",(N-ratio**2).show())
    # Same work cannot be counted a second time.
    J=qcharge(2/(1+c))
    lo=J*(noise/I(".0009342"))**2
    hi=J*(noise/I(".0009341"))**2
    initial=pi/32
    require(I(".9")*initial/4<lo,"uniform shortfall")
    possible=4*hi/initial
    necessary=4*lo/initial
    print("effective unbraked charge needed",lo.show(12),hi.show(12))
    print("uniform upper bound at 90%",(I(".9")*initial/4).show())
    print("uniform efficiency threshold bracket",necessary.show(10),possible.show(10))
    # A nearly instantaneous uniform ramp ending at .005, z=1/2.
    require(initial/(4*I("1.005")**2)>hi,"perfect conversion example")
    def slope(r):
        q=r*r
        return 1-q/4+64*A/49*exp(-q/56)*(2*q/7-1)
    a,b=I("2.04733356355"),I("2.04733356357")
    require(slope(a)>0>slope(b),"peak bracket")
    print("unique peak radius between",a.show(11),"and",b.show(11))


if __name__=="__main__":
    margin()
    lower.prove("1.9291",False)
    upper.check_rows()
    upper.control_grid()
