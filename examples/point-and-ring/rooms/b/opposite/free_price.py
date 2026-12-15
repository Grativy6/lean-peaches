"""Rational enclosures for the free-angle cost and the small-cover exclusion.
See free.md. No evaluation of asin, fourth roots or noninteger powers.
"""
from fractions import Fraction as Q
from price import I, pi, trig, show, check


def square_margin(d):
    check(d.lo>=0 and d.hi <= pi.lo/30, "margin domain")
    return 1-trig(8*d,1)


def sign_bill(d):
    s,c=trig(4*d,1),trig(4*d,0)
    check(c.lo>s.hi, "live")
    return 32/(c-s)**2 + Q(1,100)/d**2, 256*(c+s)/(c-s)**3-Q(1,50)/d**3


def crossing():
    # sin(8d) strictly increases in the permitted range.
    d=I("0.0566020743431156","0.0566020743431158")
    check(d.lo>Q(1,20) and d.hi<pi.lo/36,"crossing inside")
    check(square_margin(I(d.lo)).lo > Q(9,16) > square_margin(I(d.hi)).hi,
          "transition")
    joint=Q(512,9)+Q(1,100)/d**2
    check(Q("60.01018739")<joint.lo and joint.hi<Q("60.01018740"),"whole threshold")
    print("joint residual in degrees",show(180*d/pi,9))
    print("joint price",show(joint,10))
    print("sign only, no purchase",show(32/square_margin(pi/36),9))
    x=I("0.03493158432188423")
    f,df=sign_bill(x)
    # Tangent on the radian interval of length < 1.
    inf=I(f.lo-df.size(),f.hi)
    check(Q("52.3837678")<inf.lo and inf.hi<Q("52.3837679"),"sign price")
    print("sign only, optional purchase",show(inf,9))
    # A simple witness at 60.019, with actual residual at most .05659.
    cost=Q("3.123")+8*Q("7.112")
    check(cost==Q("60.019") and Q("3.123")*Q("0.05659")**2>=Q("0.01"), "reference")
    check(square_margin(I("0.05659")).lo>Q(9,16)>4/Q("7.112"), "joint witness")
    print("one working charge",str(cost))


def small_cover():
    # M(d)^2 <= a + b*R, including the retained-prior branch.
    a,b=Q("0.43"),Q("0.05")
    f=1-trig(I("0.4"),1)
    slope=trig(I("0.4"),0)/20
    check((f-4*slope).hi<a and slope.hi<b, "tangent at R=4")
    check(square_margin(pi/36).hi<a, "prior cap")
    # k=3 and k=4 are eliminated already by coverage.
    for k,ceiling in [(5,Q("0.571")),(6,Q("0.835")),(7,Q("0.975"))]:
        total=Q("60.011")
        low=Q(4*k**3,(k-2)**2)
        cash=total-low
        check(low > k*total/8,"product decreasing beyond coverage floor")
        # Differentiate (cash-R)^(8-k) * (a + bR)^8 and cancel positive factors.
        r=(8*cash-(8-k)*a/b)/(16-k)
        check(0 < r < cash, "interior maximum")
        ratio8=(low/k)**k*((cash-r)/(8-k))**(8-k)*((a+b*r)/4)**8
        check(0 < ratio8 < ceiling**8 < 1, "insufficient product")
        print(k,"useful probes, max of upper bound at R =",show(I(r),7),
              "ratio strictly below",str(ceiling))


if __name__=="__main__":
    crossing()
    small_cover()
