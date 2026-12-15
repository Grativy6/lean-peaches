"""Independent numerical integration and point tests of the coupled example.
Evaluates radial velocities in physical units, with no undisturbed battery.
"""
from math import exp,pi,fsum,hypot,sqrt
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"shared"))
from physical_check import weights

end=.02


def check(ok,label):
    if not ok:
        raise ArithmeticError(label)


def quad(f,a,b,n):
    half=(b-a)/(2*n)
    return half*fsum(w*(f(a+half*(2*i+1-z))+f(a+half*(2*i+1+z)))
                     for i in range(n) for z,w in weights)


def amount(t):
    return .2*(1-max(0.,1-50*t)**2)


def rate(t):
    return 20*max(0.,1-50*t)


def gauss(t,r,a):
    s=a+2*t
    return exp(-r*r/s)/(s*s)


def ang(t,r):
    return gauss(t,r,2)-amount(t)*gauss(t,r,1)


def velocity(t,r):
    return r*ang(t,r)


def removal(t,r):
    return 2*pi*r*velocity(t,r)*(rate(t)*r*gauss(t,r,1))


def dissipation(t,r):
    # The integrated full-plane strain power at viscosity 1/2.
    # r times the radial derivative of angular velocity.
    dr=2*r*(amount(t)*gauss(t,r,1)/(1+2*t)-gauss(t,r,2)/(2+2*t))
    return pi*r*(r*dr)**2


def energy(t,n):
    return quad(lambda r:pi*r*velocity(t,r)**2,0,14,n)


def account(n,m):
    w=quad(lambda t:quad(lambda r:removal(t,r),0,14,n),0,end,m)
    d=quad(lambda t:quad(lambda r:dissipation(t,r),0,14,n),0,end,m)
    a=energy(0,n)
    b=energy(end,n)
    err=abs(a-w-d-b)
    check(err<2e-12 and .9*w>.045,"energy")
    print("radial/time panels",n,m,"initial",f"{a:.13f}","at shutdown",f"{b:.13f}")
    print("  work",f"{w:.13f}","viscous",f"{d:.13f}","balance error",f"{err:.3g}")
    print("  stored at 90%",f"{.9*w:.13f}","after meter",f"{.9*w-.045:.13f}")
    return w,d


def press(t,r):
    # Zero at infinity. Integrate centrifugal pressure from r outwards.
    return -quad(lambda u:u*ang(t,u)**2,r,14,16)


def fields(t,x,y):
    r=hypot(x,y)
    w=ang(t,r)
    return -y*w,x*w


def test_equations(t,x,y):
    h=0.00005
    dt=0.0000005
    m=fields(t,x,y)
    xp,xm=fields(t,x+h,y),fields(t,x-h,y)
    yp,ym=fields(t,x,y+h),fields(t,x,y-h)
    tp,tm=fields(t+dt,x,y),fields(t-dt,x,y)
    r=hypot(x,y)
    rhs=(y*rate(t)*gauss(t,r,1),-x*rate(t)*gauss(t,r,1))
    p=lambda a,b:press(t,hypot(a,b))
    dp=((p(x+h,y)-p(x-h,y))/(2*h),(p(x,y+h)-p(x,y-h))/(2*h))
    residual=[]
    for j in range(2):
        lap=(xp[j]+xm[j]+yp[j]+ym[j]-4*m[j])/h**2
        adv=(m[0]*(xp[j]-xm[j])+m[1]*(yp[j]-ym[j]))/(2*h)
        residual.append((tp[j]-tm[j])/(2*dt)+adv+dp[j]-.5*lap-rhs[j])
    return max(abs(residual[0]),abs(residual[1]),abs(xp[0]-xm[0]+yp[1]-ym[1])/(2*h))


def main():
    a=account(16,4)
    b=account(32,8)
    check(max(abs(x-y) for x,y in zip(a,b))<2e-12,"refinement")
    res=max(test_equations(t,x,y) for t in [.001,.01,.019,.05,1.75,3.]
            for x,y in [(.3,.4),(1.4,-.8),(-2.,1.),(.5,2.3)])
    print("finite difference residual, 24 points",f"{res:.3g}")
    check(res<1e-6,"PDE")
    r=1.9291
    signal=velocity(1.75,r)
    low=signal-.00075/sqrt(.045)
    check(low>.02054 and energy(1.,36)<.55*pi/128,"signal")
    print("energy fraction at 1",f"{energy(1.,36)/(pi/128):.11f}")
    print("signal",f"{signal:.12f}","lowest display",f"{low:.12f}")
    x,y=0,6
    for _ in range(53):
        a=x+(y-x)/3
        b=y-(y-x)/3
        if velocity(3,a)>velocity(3,b):
            y=b
        else:
            x=a
    check(2.047<(x+y)/2<2.048,"numerical peak")
    print("direct speed maximum radius",f"{(x+y)/2:.8f}")


if __name__=="__main__":
    main()
