"""Enclose the Gram entries, normalized errors and exterior comparisons."""
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"outer"))
from arith import I,P,exp,require


def gram(r,s):
    x=I((r*s)**2)/64
    return I(r*s)/64*exp(-I(r*r+s*s)/8)*((4+I(r*r+s*s)/4)*P(x)+4*x*P(x,1))


def main():
    a,c,b=gram(2,2),gram(2,3),gram(3,3)
    k=8*exp(I(1))
    delta=I(".000030")
    require(k<I("21.747") and a<I(".17") and a+b-2*c<I(".04866"),"norm inputs")
    require(a*b-c*c>0,"two distinct directions")
    print("Gram entries 22 23 33",*(v.show(11) for v in (a,c,b)))
    print("cosine",(c/(a*b).sqrt()).show(11))
    print("opposing error upper",(k*delta*(a+b-2*c)).sqrt().show(11))
    print("separate bound for comparison",((k*delta).sqrt()*(a.sqrt()+b.sqrt())).show(11))
    one=exp(I(".375"))/2
    three=I(3)/2*exp(-I(".625"))
    twelve=6*exp(-I("17.5"))
    require(one<I(".803") and three<I(".803") and twelve<I(".000001"),"edges")
    print("reference at r=1,3,12",*(v.show(11) for v in (one,three,twelve)))
    rate=I("21.747")
    near=(delta*rate*(36+I(".17"))).sqrt()
    opposite=near*I(2).sqrt()
    center=I(".000015")+(delta*(rate*I(".17")-1)).sqrt()
    tail=(rate*delta*1505).sqrt()+I(".000001")
    require(near<I(".154") and opposite<I(".218"),"near")
    require(1-center>I(".99095") and tail<I(".99095"),"far")
    print("near upper, same and opposite sign",near.show(11),opposite.show(11))
    print("reference center remaining lower",(1-center).show(11))
    print("tail upper with N=1504",tail.show(11))
    # Boundary of the rounded test, no assertion about an actual failing flow.
    require((rate*delta*1506).sqrt()>I(".99095"),"next integer")


if __name__=="__main__":
    main()
