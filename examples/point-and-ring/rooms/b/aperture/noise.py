"""Exact arithmetic controls for the small-error window and the board's
power counterexample. See noise.md for the two different hypotheses."""
from fractions import Fraction as Q
from enclose import I, check, show, root, exponential, center, C_and_S, data
from price import pi


def threshold():
    # Energy known exactly. Each actual velocity differs from the exact
    # reference. The two positions have separation one.
    _,_,_,N,_=data(center)
    limits=[]
    for sign in [-1,1]:
        r=2+sign*I("0.01")
        C,S=C_and_S(center,r)
        check((sign*C).hi<0,"reference side")
        t=1-root(N-C*C/S)
        limits.append(t)
        print("relative aperture tolerance at radius", show(r,2),show(t,14))
    first,second=limits
    check(first.lo>second.hi,"bottleneck")
    tau=second
    check(2*(1-(1-tau)/root(N)).hi<Q(".022")**2,"same local maximum band")
    w=2+2*center
    ref=exponential(-1/(4*w))/(w*w)
    angular=ref*tau
    print("limiting error in the difference",show(angular,15))
    check(angular.lo>Q("0.00000131") and angular.hi<Q("0.00000132"),"noise window")
    # For two separately bounded equal-error reports.
    J=2*(Q("0.00075")/(angular/2))**2
    print("two-probe budget at the error threshold for h=.00075",show(J,4))


def battery():
    # Lossless outward credit at b=2, a=2, C=1 and nu=1/2.
    em4=exponential(-1)**4
    J=pi/256*(6-142*em4)
    h=Q(".00075")
    check(J.hi<Q(".044"),"charge cap")
    check(h*h > Q(".0035")**2*Q(".044"),"point error")
    print("lifetime credit",show(J,11),"best possible one-reading error",show(h/root(J),10))
    # At time 1 both energies are pi/128. The alternate has width 20 at time 3.
    check(Q(4**2,8*(14+2)**2)==Q(1,128) and (14+6)//2==10,"alternative")
    for lo,hi in [(Q("7.8"),Q("8.2")),(Q("8.2"),Q(9)),(Q(9),Q(12))]:
        # Twice the radial prefactor times r is <= 1. Each interval
        # encloses angular speed times 1/2, not speed at every radius.
        def scaled(C,a,b):
            return I(C*(1-Q(1,4)/a)/(2*b**2),C/(2*a**2))
        diff=scaled(1,lo,hi)-scaled(4,lo+12,hi+12)
        check(diff.size()<Q(".0035"),"finite interval")
        print("reference widths",str(lo),str(hi),"maximum gap <=",show(I(diff.size()),9))
    tail=max(Q(1,2*12**2),Q(4,2*24**2))
    check(tail<Q(".0035"),"tail")
    print("reference width >= 12, gap <=",show(I(tail),9))


if __name__=="__main__":
    threshold()
    battery()
