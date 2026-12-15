"""Independent numerical comparisons with no polynomial expansion.
This is a control. The outer enclosures use the moment calculations instead.
"""
from decimal import Decimal as D, localcontext


def arctan_inverse(k):
    return sum(D((-1)**i)/(2*i+1)/D(k)**(2*i+1) for i in range(70))


def integrate(n,pi):
    nodes=[]
    for i in range(9*n+1):
        z=(-(D(i)/n)**2).exp()
        nodes.append((z,z**3/(4*pi*n)*(1 if i==0 else 2)))
    def f(l):
        return sum(m*(1-l*z)/(1+l*z)**2 for z,m in nodes)
    a,b=D(1),D("1.5")
    for _ in range(144):
        t=(a+b)/2
        if f(t)>0:
            a=t
        else:
            b=t
    c=sum(m/(1+t*z) for z,m in nodes)
    gamma=2*t.sqrt()*c
    nearest=sum(m/z for z,m in nodes)
    ratio=nearest/(t.sqrt()*gamma)
    return t,c,gamma,ratio


def physical():
    def v(a,r):
        return r/(a+6)**2*(-r*r/(a+6)).exp()
    a,b=D("0.625"),D("7.625")
    def V(r):
        return (5929*v(b,r)-441*v(a,r))/1024
    def g(r):
        return (5929*v(b,r)*(1-2*r*r/(b+6))-441*v(a,r)*(1-2*r*r/(a+6)))/1024
    l,u=D(2),D(3)
    for _ in range(170):
        s=(l+u)/2
        if g(s)>0:l=s
        else:u=s
    return s,V(s)


if __name__=="__main__":
    with localcontext() as ctx:
        ctx.prec=68
        pi=16*arctan_inverse(5)-4*arctan_inverse(239)
        s,m=physical()
        vals=[integrate(n,pi) for n in (18,26)]
        assert max(abs(a-b) for a,b in zip(*vals))<D("1e-40")
        t,c,gamma,ratio=vals[1]
        assert D("1.20882274753")<t<D("1.20882274755")
        L=pi/2*m**4/gamma**2
        r=m*m/(t.sqrt()*gamma)
        assert D(".00055696427689")<L<D(".00055696427692")
        assert D(".0171266498965")<r<D(".0171266498970")
        assert D("1.0261755270")<ratio<D("1.0261755272")
        print("two grid steps agree within 1e-40")
        for name,value in [("root",t),("gamma",gamma),("nominal radius",s),
                           ("nominal speed",m),("scaled energy",L),
                           ("scaled radius",r),("radius ratio",ratio)]:
            print(name,f"{value:.24f}")
