"""Rational enclosures for the radial gap under the two 10 ppm bounds.
The only exponentials needed in this file have small arguments.
"""
from pathlib import Path
from fractions import Fraction as Q
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"outer"))
from arith import I,exp,pi,P,require

E=exp(I(1))
k=E*(2/pi).sqrt()
z=I(".99999")
p=I("1.00001")
budget=p-z*z
tiny=I("1e-18")
L=I("15367.466")
R=I("15367.4666")
U=I("15367.467")
eps=I("4e-9")
theta=z+I("1e-15")


def interior(s):
    # Normalized product <L_s,L_2>, its derivative, and the projected H.
    x=s*s/16
    u,v,w=P(x),P(x,1),P(x,2)
    y=5+4*x
    A=y*u+4*x*v
    Ax=4*u+(y+4)*v+4*x*w
    pref=E/4*exp(-(s*s+4)/8)
    K=pref*s*A
    derivative=pref*((1-s*s/4)*A+s*s/8*Ax)
    a=exp(I(".5")-s*s/8)/2
    return K,K-s*a,derivative-(1-s*s/4)*a


K22=interior(I(2))[0]


def diag(r):
    t=1/r**2
    return k*r*(1-t/2+I(-12,15)*t**2)


def near():
    # For r=12..30, k_r <= 1/4 and area one. Through radius 12
    # the preceding count-free check from paired-error applies.
    err=(8*E*I(".00003")*(30**2)/4).sqrt()
    require(err<I(".39") and 6*exp(-I("17.5"))<I(".000001"),"middle")
    require(K22<I("3.663") and (K22*I(".00003")).sqrt()<I(".011"),"center")
    # The crude cross majorant decreases for r>=30 and s<=3.
    cross=8*E*90/64*(4+I(33)**2/4)*exp(-I(60))
    require(cross<tiny and 15*exp(-I(60))<tiny,"cross")
    worst=0
    n=128
    for i in range(n):
        s=I(1+Q(2*i,n),1+Q(2*i+2,n))
        _,H,dH=interior(s)
        require(H>I(-5) and H<I(5) and dH>I("-1.5") and dH<I("1.5"),"local variation")
        worst=max(worst,dH.b,-dH.a)
    print("interior cells",n,"absolute slope bound",I.raw(worst,worst).show(9))


def lower():
    # Compare either sign at r to the value at 2 after removing the
    # projection onto the paid unit direction.
    sq=p*(1-tiny)**2-budget*(K22+diag(L)+2*tiny)
    require(sq>0,"lower exclusion")
    print("K22",K22.show(14),"coefficient of r",k.show(14))
    print("compare through 15367.466, positive squared margin",sq.show(14))


def upper():
    # D = projection of L_R - L_2 off the unit direction b.
    aR=I.raw(0,tiny.b)
    RR=diag(R)
    D2=RR+K22-2*aR-(1-aR)**2
    beta=(1+eps)/D2
    slack=p-theta**2*(1+(1+eps)**2/D2)
    require(slack>I("1e-14") and theta>z,"meter interior")
    require(beta<I(".00003001") and beta>0,"positive correction")
    print("diagonal at 15367.4666",RR.show(11))
    print("beta",beta.show(15),"pressure slack",slack.show(18))
    # Control the nearby shift of the inner crest.
    require(Q(13,85)>Q(15,100),"reference curvature")
    loss=(I("1.5")*beta)**2/I(".6")+2*beta*tiny
    require(loss<I("3.4e-9") and eps-loss>I("5e-10"),"inner crest")
    require(exp(-I(".625"))/2-5*beta-beta*tiny>0,"sign")
    print("inner lift at most",loss.show(14),"strict surplus at least",(eps-loss).show(14))
    # All s>=U. The log upper bound relative to k*R decreases with d=s-R.
    d=U-R
    h=d/(2*R)-d*d/8+d*d/(4*R**2)+15/R**4
    deriv=1/(2*R)-d/4+d/(2*R**2)
    require(deriv<0 and R>2,"tail monotonicity")
    far=k*R*exp(h)
    gap=beta*(RR-far)-2*tiny-beta*tiny
    require(gap>I("4e-9") and beta*RR>I(".99"),"outer tail")
    print("tail surplus beyond 15367.467 at least",gap.show(14))


if __name__=="__main__":
    near()
    lower()
    upper()
