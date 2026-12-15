"""Outward arithmetic for the delayed-turn energy threshold.
Pressure norm is half L²(dy). Initial energy is pi/2 times L²(y dy).
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"outer"))
from arith import I, P, exp, pi

X=Q(21,16)
Y=Q(77,16)
EPS=Q(1,10**6)
Z=1-EPS
B=(3*EPS-EPS**2)/128
S=Q("2.92588")
RLO,RHI=700000,745000
CENTRAL=Q(".059417")
TARGET=Q("23763.9355")
UPPER=Q("23763.93994")
TINY=Q(1,10**30)
# At t=1 the unit columns are exp(-y/(2*l)).
ref={Y:Q(1,16),X:-Q(1,16)}


def gram(x,y):
    return 2*x*y/(x+y)


def turn(x):
    return (gram(x,Y)-gram(x,X))/2


def speed(row,r):
    r=r if isinstance(r,I) else I(r)
    return r*sum(coef*(k/(k+2))**2*exp(-r*r/(2*(k+2)))
                 for k,coef in row.items())


def start(row):
    return {2*k-2:4*k*k*v for k,v in row.items()}


def ip(q,s):
    return sum(a*b/(x+y)**2 for x,a in q.items() for y,b in s.items())


def power(h,n=10):
    # Polynomial (1+h z)^(-1) expanded at z=1/2.
    return [sum(comb(i,j)*(-h)**j*(h/2)**(i-j)/(1+h/2)**(i+1)
                for i in range(j,n+1)) for j in range(n+1)]


def kernel(d):
    return 1/(2*(2*pi*d).sqrt())


def pair(q,u,p,v,moment,r,exact=False):
    # Order -1,0,1 corresponds to dy, y dy, y² dy after normalization.
    # Sum the first correction before bounding the remainder.
    z,linear,remainder=I(0),I(0),I(0)
    for i,a in enumerate(q):
        for j,b in enumerate(p):
            t,s=u+2*i,v+2*j
            d=t+s
            h=Q(t*s,d)
            c=kernel(d)
            coef=-Q(3*d,8)+{0:0,1:h,-1:3*h}[moment]
            z+=c*(a*b)
            linear+=c*(a*b*coef)
            remainder+=c*(abs(a*b)*40*d*d)
    w=I(1)/(r*r) if exact else I(0,Q(1)/(r*r))
    center=z+linear*w
    error=remainder/(r**4)
    return center-error,center+error


def reference():
    m=speed(ref,S)
    t=I(S**4/64)
    J=S*S/64*exp(-I(S*S)/4)*((4+S*S/2)*P(t)+4*t*P(t,1))
    cost=J-128*m*m
    print("nominal amplitude",m.show(13),"center residual",cost.show(13))
    assert cost<CENTRAL and CENTRAL<Q(".245")**2
    assert Z*m>Q(".04079904395")
    return m


WIDTHS="7.625 2.05 2.1 2.28 2.44 2.82 3.2 3.9 4.7 6 10 13"
MASSES="""24.555244 -360.154877 782.967911 -6984.671304 15564.660733
-23625.813229 22582.124593 -12435.048892 5534.556734 -1150.346684
100.566711 -28.162114"""


def start_correction():
    q=dict(zip(map(Q,WIDTHS.split()),map(Q,MASSES.split()),strict=True))
    assert len(q)==12 and all(2<k<=13 for k in q) and sum(map(abs,q.values()))<10**5
    d=2*Z*ip(start(ref),q)-ip(q,q)
    C2=sum(2*c*b*(x-2)*(y-2)/(x+y-4)**3 for x,c in q.items() for y,b in q.items())
    print("initial credit", (pi*d/2).show(10),"shift cost norm",I(C2).sqrt().show(8))
    assert pi*d/2>Q(".2947") and 0<C2<800**2


def acceptance():
    m=reference()
    start_correction()
    # Coarse radius exclusion via the two one-sided estimates.
    peak=Z*m-(I(CENTRAL)*B).sqrt()
    lo=(I(B)*kernel(4)*(RLO+10/Q(60000))).sqrt()+TINY
    # The preliminary radius exclusion also covers the example at 23763.94.
    hi=(2*23764/pi*kernel(6)/RHI).sqrt()
    assert lo<peak and hi<peak
    print("initial radius cuts",lo.show(12),peak.show(12),hi.show(12))
    # Bound all distant and fixed-scale cross terms by a generous common tail.
    assert exp(I(-60))<Q("1e-24") and Q("1e-24")**4*10**38<TINY/10000 and RLO**2>100*240
    A=2*(TARGET-Q(".2947"))/pi
    b2=A/B
    b=b2.sqrt()
    assert b/RHI>Q("1.078") and b/RLO<Q("1.149")
    print("comparison range",(b/RHI).show(10),(b/RLO).show(10))
    budget=2*A+800**2/b2
    floor=Z*m-Q(".245")*800/b2-I(TINY)*10
    assert floor>0
    # Scale both sides by b in the final squared comparison.
    F=b*floor**2/budget-(CENTRAL+TINY)/b
    print("limit for h a + b/h", F.show(15))
    return F

def upper_pair(mid):
    h=mid**2
    b=[h*q for q in power(h)]
    a=[Q(1)]+[-e for e in b]
    assert sum(map(abs,a))<40 and sum(map(abs,b))<40
    _,first=pair(a,3,a,3,0,RLO)
    _,second=pair(b,4,b,4,1,RLO)
    return first,second


def partition(left,right,ceiling):
    mid=(left+right)/2
    A,B=upper_pair(mid)
    l=A*left+B/left
    r=A*right+B/right
    if l<ceiling and r<ceiling:
        return [(left,right,l,r)]
    assert right-left>Q("0.0000001"),(left,right,l.show(15),r.show(15))
    return partition(left,mid,ceiling)+partition(mid,right,ceiling)


def lower_bound():
    limit=acceptance()
    ceiling=I("0.044199476")
    assert ceiling<limit
    intervals=partition(Q("1.078"),Q("1.149"),ceiling)
    assert intervals[0][0]==Q("1.078") and intervals[-1][1]==Q("1.149")
    assert all(u[1]==v[0] for u,v in zip(intervals,intervals[1:]))
    print("whole interval, panels",len(intervals))
    for lo,hi,l,r in intervals:
        print("panel",lo,hi,l.show(13),r.show(13))
    print("all endpoint tests below",ceiling.show(11))
    print("largest upper",max((v for row in intervals for v in row[2:]),key=lambda z:z.b).show(14))


if __name__=="__main__":
    lower_bound()
