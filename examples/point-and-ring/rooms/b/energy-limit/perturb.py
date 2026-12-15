"""Exact finite controls of a turn-preserving cheaper variation.
One is a wide swirl at the actual observation times but with different
readings. The other uses the one-ppm allowances and starts inside.
"""
from finite import Q, I, X, Y, exp


def determinant(M):
    a,b,c=M
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-c[(i+1)%3]*b[(i+2)%3]) for i in range(3))


def t(b):
    return (Y-X)/((b+2+2*X)*(b+2+2*Y))


def field(r,b):
    return r*exp(-I(r*r)/(b+6))/(b+6)**2


def check(widths,F,scale,h,disk=False):
    def energy(a,b):
        return 1/(a+b)**2
    def pressure(a,b):
        return 1/((a+2)*(b+2)*(a+b+4))
    def bilinear(fn,u,v):
        return sum(x*y*fn(a,b)for x,a in zip(u,widths) for y,b in zip(v,widths))
    def dot(u,v):
        return sum(x*y for x,y in zip(u,v))
    rows=[[sum(x*f(a,b) for x,a in zip(F,widths)) for b in widths]
          for f in [energy,pressure]]+[[t(b)for b in widths]]
    d=determinant([row[:3] for row in rows])
    assert d
    def solve(rhs):
        return [determinant([row[:i]+[v]+row[i+1:3] for row,v in zip(rows,rhs)])/d
                for i in range(3)]
    T=dot(F,rows[2])
    P=bilinear(pressure,F,F)/2
    D=solve([v-scale*r[3]for v,r in zip([-1,0,0],rows)])+[Q(scale)]
    J=solve([0,1,0])+[Q(0)]
    assert [dot(row,D) for row in rows]==[-1,0,0]
    assert [dot(row,J) for row in rows]==[0,1,0]
    A=bilinear(pressure,D,D)/2
    B=bilinear(pressure,D,J)
    C=bilinear(pressure,J,J)/2
    lo=-2*A*h*h
    test=lambda u:u+A*h*h+B*h*u+C*u*u
    assert test(lo)<0<test(0)
    max_energy_change=-h+Q(1,2)*(h*h*bilinear(energy,D,D)+
        2*h*abs(lo)*abs(bilinear(energy,D,J))+lo*lo*bilinear(energy,J,J))
    assert max_energy_change<0
    low,high=(Q(3),Q(4)) if disk else (Q("2.92588"),Q(10))
    change=[field(high,u)-field(low,u) for u in widths]
    dc=dot(D,change)
    dj=dot(J,change)
    assert dc>0
    exact_gain=h*dc+I(lo,0)*dj
    assert exact_gain>0
    if disk:
        # The one-term starting flow increases through radius 3.
        err=sum((h*abs(d0)+abs(lo*j0))/(a+6)**2 for d0,j0,a in zip(D,J,widths))
        assert dot(F,change)>7*err
    else:
        assert T==Q(1,16) and Q(1,256)<P<Q("1.000001")/256
    print("widths",*map(str,widths),"T",T,"P",P)
    print("step",h,"four-column contrast slope",dc.show(12),"gain",exact_gain.show(18))
    print("energy decrease / pi exceeds",float(-max_energy_change),"disk example",disk)


if __name__=="__main__":
    check(list(map(Q,[26,1,2,4])),list(map(Q,[1,0,0,0])),10**6,Q("1e-13"),True)
    check([2*X-2,2*Y-2,Q(2),Q(4)],
          [4*X**2*(-Q(1,16)+Q(1,10000)/X),4*Y**2*(Q(1,16)-Q(1,10000)/Y),Q(0),Q(0)],
          200,Q("1e-9"))
