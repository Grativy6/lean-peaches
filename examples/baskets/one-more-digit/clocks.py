"""Rational design times and integer readings. Bit zero belongs to x0, bit one to y0."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib
here=Path(__file__).resolve().parent
kit=here.parent
folders=dict(enumerate('forced-type when-to-look borrowed-digit one-ellipse four-holdouts first-slip one-corner'.split(),76))
T=10**13
clocks={
    7:[45882792291,1498291260676,5033357318844,8489302964155,9941682797583],
    8:[125422460,1464281294940,4999687846600,8535492318420,9999700114850],
    9:[927840,1464472218010,4999997710630,8535531182120,9999999385800],
   10:[n*10**9 for n in [58,1724,5234,8281,9942]],
   11:[n*10**10 for n in [0,125,444,828,1000]],
   12:[i*T//4 for i in range(5)]}
def need(ok,c):
    if not ok:raise ValueError(c)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def location(t,d=T):
    x=1117906717836720*d*d+938082390840*d*t+220085019*t*t
    y=-114726784278288*d*d+652213807728*d*t-119305347*t*t
    z=1324473818080*d*d-620267928*d*t-988036*t*t
    a,b=1396*d,1396*d-497*t
    need(z>0 and (2*x+379*z)*(148*a+b)+(2*y-308*z)*(641*a-b)==0 and
        (2*x-874*z)*(438*a+b)-(2*y+1078*z)*(396*a-b)==0,'joint')
    return Q(x,z),Q(y,z)
def closest(s):
    need(s.denominator!=2,'tie')
    return round(s)
def readings(ticks,d):
    return [(closest(x*10**d),closest(y*10**d))for x,y in map(location,ticks)]
def flat(p):return [x for pair in p for x in pair]
def pairs(a):return list(zip(a[::2],a[1::2],strict=True))
def sign(i):return 1 if (409>>i)&1 else -1
def pieces(l,h):
    ticks=clocks[l]
    a=flat(readings(ticks,l));b=flat(readings(ticks,h));k=10**(h-l)
    delta=[2*(y-k*x)for x,y in zip(a,b,strict=True)]
    need(k>=10 and all(abs(z)<=k for z in delta),'inconsistent grid')
    return b,[(i,1 if z>0 else -1)for i,z in enumerate(delta) if abs(z)==k]
def area(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def diag(xs):
    def term(i,j,k):return area(xs[i],xs[j],xs[k])
    u=term(0,2,4)*term(1,2,3)
    v=term(0,1,2)*term(2,3,4)
    def ray(x,y):
        def slope(i,j):return (xs[j][0]-xs[i][0])*y-(xs[j][1]-xs[i][1])*x
        return v*slope(0,4)*slope(1,3)-u*slope(0,1)*slope(3,4)
    a=ray(1,0);c=ray(0,1);b=ray(1,1)-a-c
    return a,b*b-4*a*c,u*v*(u+v)*term(0,1,4)*term(0,1,3)*term(0,3,4)*term(1,3,4)
