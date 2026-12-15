"""Rational and outward checks for the fixed pressure and delayed turn.
No grid is used to infer the threshold or the width guarantees.
"""
from pathlib import Path
from fractions import Fraction as Q
import sys
from math import factorial

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"outer"))
from arith import I,exp,pi
from laguerre import diagonal

X,Y=Q(21,16),Q(77,16)
E=Q(1,10**6)
RHO=(I(3)*E/256).sqrt()


def fit(s):
    u,v=X+3-s,Y+3-s
    return u,v,(Y/v)**2/16,(X*v/(Y*u))**2,(1/u-1/v)/2


def slope(s,q):
    u,v,A,z,w=fit(s)
    return 1-I(q)/v+z*exp(-I(q)*w)*(I(q)/u-1)


def height(s,r):
    u,v,A,z,w=fit(s)
    r=I(r) if not isinstance(r,I) else r
    return A*r*(exp(-(r*r)/(2*v))-z*exp(-(r*r)/(2*u)))


def root(left,right,func):
    left,right=Q(left),Q(right)
    assert func(left)>0 and func(right)<0
    for _ in range(44):
        mid=(left+right)/2
        val=func(mid)
        if val>0:left=mid
        elif val<0:right=mid
        else:raise ValueError("inconclusive sign")
    return I(left,right)


def exact(s):
    x,y=X,Y
    assert (y-x)**2==2*(x+y)
    assert 0<=s<x
    # Actual physical widths and strengths. No use of the test formula.
    terms=[(2*(y-s),y*y/4),(2*(x-s),-x*x/4)]
    at=[(a+2*s,c) for a,c in terms]
    P=sum(c*d/(2*u*v*(u+v)) for u,c in at for v,d in at)
    T=sum(c*(y-x)/((u+2*x)*(u+2*y)) for u,c in at)
    assert (P,T)==(Q(1,256),Q(1,16))
    print("pressure time",s,"width and coefficient pairs",[(str(a),str(c)) for a,c in terms])
    print("raw values",P,T,"slope sign test",slope(s,9).show(10))
    u,v,A,z,w=fit(s)
    q=root(v,3*v,lambda r:slope(s,r))
    radius=q.sqrt()
    M=height(s,radius)
    assert (radius>3 if s==0 else 1<radius<3)
    print("peak radius",radius.show(11),"speed",M.show(12))
    return M


def local():
    # Heat estimate for the derivative of r H(3,r^2), including covariance.
    for s,r in [(0,3),(1,4)]:
        u,v,A,z,w=fit(s)
        assert 0<z<1 and 0<w and -1/v+z*(1/u+w)<0
        rate=A*exp(-I(r*r)/(2*v))*slope(s,9)
        tau=3-s
        change=RHO*(I(1)+Q(r*r,tau)).sqrt()/I(tau).sqrt()
        if s==0:
            assert rate>Q(".000189") and change<Q(".000126")
        else:
            assert rate<Q("-.000504") and change<Q(".000230")
        print("derivative control",s,"nominal edge",rate.show(10),"error <=",change.show(10))
    unit=RHO/I(2).sqrt()
    assert slope(1,1)>0
    assert height(1,4)>4*unit
    middle=height(1,3)-3*unit
    assert middle>Q(".04053")
    assert height(1,1)+unit<Q(".021")
    assert height(1,4)+12*unit<Q(".036")
    assert height(1,12)<Q(".00001")
    assert height(1,12)+(I(60000)*3*E/128).sqrt()<Q(".038")
    assert I(1)/(2*pi.sqrt())+3*exp(-I(9))<1
    print("at three",middle.show(10),"exterior through 60000 covered")


def contour():
    m=221477
    B=m+766
    H=I(B)/766
    assert sum(Q((-1)**j,factorial(j)*(j+1)**2) for j in range(5))<Q(".8")
    a,b=I("13.7"),I("8.03")
    assert exp(a)>4*B and exp(b)>4*766
    C=B/pi+(a+I(".8")+Q(1,4*B)+H*(b+I(".8")+Q(1,4*766)))/pi**2
    C+=(1+H+(1+H**2)/(2*B))/(2*pi**2)
    assert C<71018
    print("contour bound for",m,"terms",C.show(9))
    tail=Q(169,4)
    assert I("1.5")*((1+tail)*exp(-I(tail))).sqrt()<Q("1e-8")
    R=60000
    # y>r²/2 in the main term, y<=r²/2 in the lower Gaussian tail.
    assert 1/(1-Q(512,R**2))<Q("1.00000015")
    assert I(R)/2*exp(-I(60))<Q("1e-16") and R**2>128*60
    u,v,A,z,w=fit(1)
    assert R**2>120*v and R*A*exp(-I(60))<Q("1e-16")
    M=height(1,Q("2.92588"))
    gap=M-I("1e-16")-(I(3)*E/128).sqrt()*(
        (I("2.25")+71018*I("1.00000015")).sqrt()+I("1e-8")+I("1e-16"))
    assert gap>Q("3e-7")
    print("far comparison at 2.92588",M.show(12),"margin",gap.show(12))


def witness(M):
    n=223120
    lo,hi=diagonal(n)
    threshold=(1-E)**2*M**2*128/(3*E-E**2)
    assert threshold<Q("71021.34")<lo
    print("required evaluation",threshold.show(9),"certified",I(lo,hi).show(9))
    gap=(I(3*E-E**2)/128*lo).sqrt()-(1-E)*M
    assert gap>Q("4e-9")
    print("limiting exterior margin",gap.show(13),"total widths",n+2)


if __name__=="__main__":
    exact(0)
    best=exact(1)
    s=root(0,1,lambda r:slope(r,9))
    print("unique crossing",s.show(12))
    local()
    contour()
    witness(best)
