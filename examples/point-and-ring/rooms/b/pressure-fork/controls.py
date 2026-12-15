"""Exact moments and outward bounds on a five-width example at T=5/4.
All widths throughout this script are starting widths.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"outer"))
from arith import I,exp,require

T=Q(5,4)
knots=[Q(1),Q(3),T,2*T+1]
widths=[2*t for t in knots]
eps=Q(1,10**6)
radius=Q(1001,1000)*eps


def solve(mat):
    a=[row.copy() for row in mat]
    for i in range(len(a)):
        p=a[i][i]
        require(p!=0,"pivot")
        a[i]=[x/p for x in a[i]]
        for j in range(len(a)):
            if i!=j:
                a[j]=[x-a[j][i]*y for x,y in zip(a[j],a[i])]
    return [v[-1] for v in a]


def interpolate(values):
    # A_t - A_0 at the four nonzero endpoints.
    return list(zip(widths,solve([[-t/(a*(a+2*t)) for a in widths]+[v]
                                  for t,v in zip(knots,values)])))


def primitive(f,t):
    return sum(c/(2*(x+2*t)) for x,c in f)


def inner(f,g,t):
    return sum(c*d/(2*(x+2*t)*(y+2*t)*(x+y+4*t)) for x,c in f for y,d in g)


def normsq(f,t=0):
    return inner(f,f,t)


def balance(f):
    return 2*normsq(f)+8*normsq(f,1)-Q(81,8)*normsq(f,T)


def seed(x):
    start=[(x*x,2*x**3)]
    f=start+interpolate([primitive(start,0)-primitive(start,t) for t in knots])
    require(all(primitive(f,t)==primitive(f,0) for t in knots),"null seed")
    require(all(inner(f,[(w,Q(1))],0)==0 for w in widths),"orthogonal")
    return f


def derivative(f):
    return sum(I(c/(a+6)**2*(1-Q(8)/(a+6)))*exp(I(-Q(4)/(a+6))) for a,c in f)


def check():
    e0=interpolate([Q(1),Q(1),Q(0),Q(1)])
    e1=interpolate([Q(0),Q(1),Q(0),Q(1)])
    for j,e,top,cost in [(0,e0,60,5),(1,e1,15,2)]:
        require(normsq(e)<top**2,"column")
        require(derivative(e)**2<cost**2,"column derivative")
        print("column",j,"norm upper",I(normsq(e)).sqrt().show(7),
              "derivative",derivative(e).show(7))
        expect=[Q(int(j==0)),Q(1),Q(0),Q(1)]
        require([primitive(e,t)-primitive(e,0) for t in knots]==expect,"coordinates")
    # Ball and lipschitz constants. Leave room for a further small seed.
    K=2*60+8*15
    room=Q(1,10**10)
    require(eps+room+K*radius**2<radius and 2*K*radius<Q(1,2000),"contraction")
    cost=Q(161,8)*(eps+radius)*(room+K*radius**2)/eps**2
    require(cost<Q(".014"),"balance error")
    print("contraction upper",float(2*K*radius),"balance change / epsilon^2",float(cost))
    for j in [15,25]:
        f=seed(Q(j))
        require(normsq(f)<=1,"seed")
        require(balance(f)>cost if j==15 else balance(f)<-cost,"opposite signs")
        print("x",j,"norm squared",I(normsq(f)).show(9),"balance",I(balance(f)).show(10))
    slopes=[derivative(interpolate([Q(int(i==j)) for i in range(4)])) for j in range(4)]
    # For all 15<=x<=25 enclose the seed slope, including the interpolation.
    low=I(1)
    high=I(0)
    cells=8192
    for i in range(cells):
        x=I(15+Q(10*i,cells),15+Q(10*(i+1),cells))
        v=x*x+6
        h=2*x**3/v**2*(1-8/v)*exp(-4/v)
        h+=sum(2*I(t)*x/(x*x+2*I(t))*d for t,d in zip(knots,slopes))
        if h.b>high.b:
            high=I.raw(h.b,h.b)
        if h.a<low.a:
            low=I.raw(h.a,h.a)
    require(low>I(".009"),"outward slope cover")
    gain=I(eps)*low-26*I(radius)**2
    upper=I(eps)*high+26*I(radius)**2
    require(gain>I("1.05e-8") and upper<I("1.75e-8"),"derivative after correction")
    print("full derivative upper",upper.show(14))
    # v_B'' = -2*r/512 * exp(-r²/8) * (3-r²/4).
    q=I(2,"2.000002")
    curvature=2*q/512*exp(-q**2/8)*(3-q**2/4)
    err=2*I(radius)
    require(curvature-err>I(".009") and curvature+err<I(".01"),"local curvature")
    require(2*exp(-I("1.125"))*I(".75")/512>err,"whole band concavity")
    require(exp(-I("1.125"))/64>I(radius),"positive angular factor")
    require(2*I(10).sqrt()*I(radius)<I(".197")*exp(-I(".5"))/32,"exterior gap")
    print("curvature including disturbance",(curvature+I(-2*radius,2*radius)).show(9))
    print("slope cells",cells,"lower bound",low.show(10),
          "full derivative lower",gain.show(14))


def times():
    for t in (Q(9,8),Q(5,4)):
        S=1+2*t
        marks=[Q(1,32),Q(1,256),1/(4*(2+2*t)**3),t/(2*(2+2*t)),(S-3)/(8*(2+2*S))]
        print("T",t,"marks",*(str(a) for a in marks),"10 minus weight",10-2*(1+t)**2)
    c=I(5).sqrt()-1
    print("change time",c.show(13),"complementary turns",(1-c/2).show(13))
    require(12*I(".00000028")*1024*exp(I(1))<I(".0985")**2,"noise comparison")


if __name__=="__main__":
    times()
    check()
