"""Numerical cross-check of the threshold. The enclosure lives in joint.py
and outside.py. This comparison uses decimal quadrature of the unexpanded
Gaussian bridge integrals and the actual center profile.
"""
from decimal import Decimal as D, localcontext
from functools import lru_cache
from pathlib import Path
import joint, outside

HERE=Path(__file__).resolve().parent


def dec(q):
    return D(q.numerator)/D(q.denominator)


def pi_value():
    def arctan_inv(n):
        total=D(0)
        for j in range(91):
            total+=D((-1)**j)/((2*j+1)*D(n)**(2*j+1))
        return total
    return 16*arctan_inv(5)-4*arctan_inv(239)


def polynomial(l,m):
    # Multiply the geometric series by the affine polynomial, one step at a time.
    d=1+l/2
    v=[1/d]
    for _ in range(m):
        v=[1/d+l*v[0]/(2*d)]+[l*(z/2-x)/d for x,z in zip(v,v[1:]+[D(0)])]
    return v


def gamma_grid(size):
    # Substitute V=t² before quadrature. The omitted tail above 12 is tiny.
    nodes=[(D(i)/size)**2 for i in range(1,12*size+1)]
    return [(v,4*v*(-v).exp()/(size*pi_value().sqrt())) for v in nodes]


@lru_cache(None)
def moment(R,u,v,k):
    d=D(u+v)
    a=d/(2*R*R)
    b=2*D(u)*v/d/(R*R)
    total=D(0)
    for x,p in grid:
        # For k=-1 the omitted exponential has argument < -10^9 on the grid.
        assert 1/b-x>D(10)**9
        w=1 if k==0 else 1+b*(2-x) if k==1 else 1/(1-b*x)
        total+=p*(1-a*x).sqrt()*w
    return total/(2*(2*pi*d).sqrt())


def product(R,a,u,b,v,k):
    return sum(x*y*moment(R,u+2*i,v+2*j,k) for i,x in enumerate(a) for j,y in enumerate(b))


def direct_center():
    x,y=D(21)/16,D(77)/16
    lag=list(map(D,outside.LAGS.split()))
    mass=list(map(D,outside.STRENGTHS.split()))
    time0=[(2*k-2,4*k*k*f) for k,f in zip(lag,mass)]
    def turn(w):
        return (y-x)/((w+2+2*x)*(w+2+2*y))
    need=Z/16-sum(f*turn(w) for w,f in time0)
    time0.extend([(2*y-2,4*y*y*need),(2*x-2,-4*x*x*need)])
    pressure=sum(f*g/(2*(u+2)*(v+2)*(u+v+4)) for u,f in time0 for v,g in time0)
    assert abs(sum(f*turn(w) for w,f in time0)-Z/16)<D("1e-62")
    energy=(pi/2)*sum(f*g/(u+v)**2 for u,f in time0 for v,g in time0)
    def val(r):
        q=r*r
        vel,slope=D(0),D(0)
        for u,f in time0:
            k=u+6
            a=f*(-q/k).exp()/k**2
            vel+=r*a
            slope+=(1-2*q/k)*a
        return vel,slope
    a,b=D(2),D(3)
    for _ in range(95):
        r=(a+b)/2
        if val(r)[1]>0:a=r
        else:b=r
    speed=val(r)[0]
    print("center",f"{energy:.15f}","maximizer",f"{r:.16f}","speed",f"{speed:.18f}")
    assert speed<dec(outside.CAP) and energy<dec(outside.FEE)
    return pressure,energy,speed


def upper(size):
    global grid
    grid=gamma_grid(size)
    moment.cache_clear()
    F,E,S=direct_center()
    R=dec(outside.R)
    a=polynomial(D("1.20882"),10)
    r0=product(R,a,3,a,3,0)/R
    p=product(R,a,4,a,4,-1)/R**3
    c=product(R,a,3,[D(1)],3,0)/R
    alpha=((2*(1+eps)/256-2*F)/p).sqrt()
    fee=E+pi/2*alpha*alpha*r0
    edge=c*alpha
    print("step 1/"+str(size),"scale",f"{alpha:.12f}","cost",f"{fee:.15f}","gap",f"{edge-S:.16g}")
    assert dec(outside.ALPHA)<alpha<dec(outside.BETA)
    assert fee<dec(joint.UPPER) and edge>S
    return alpha,fee,edge


def dual():
    budget=2*(dec(joint.TARGET)-D(".2947"))/pi
    w=(budget/B).sqrt()
    hardest=D(0)
    intervals=[s.split()[1:3] for s in (HERE/"panels.dat").read_text().splitlines()
               if s.startswith("panel ")]
    assert len(intervals)==19
    last=D("1.078")
    for a,b in intervals:
        lo,hi=dec(joint.Q(a)),dec(joint.Q(b))
        assert lo==last
        last=hi
        p=((lo+hi)/2)**2
        v=[p*t for t in polynomial(p,10)]
        u=[D(1)]+[-t for t in v]
        # Integrate the exact endpoint moments in place of the interval majorants.
        for h in [lo,hi]:
            R=w/h
            x=product(R,u,3,u,3,0)
            y=product(R,v,4,v,4,1)
            hardest=max(hardest,h*x+y/h)
    print("dual panels",len(intervals),"largest endpoint",f"{hardest:.17f}")
    assert last==D("1.149") and hardest<D(".044199476")


if __name__=="__main__":
    with localcontext() as ctx:
        ctx.prec=76
        pi=pi_value()
        eps=D("1e-6")
        Z=1-eps
        B=(3*eps-eps**2)/128
        a=upper(6)
        b=upper(9)
        assert max(abs(k-l) for k,l in zip(a,b))<D("1e-42")
        dual()
