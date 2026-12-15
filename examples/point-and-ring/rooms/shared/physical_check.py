"""Numerical control independent of the coordinate-space charge integral.
Integrate traction against battery loss in physical time by Gauss quadrature.
Look for the maximum without using the equation for its location."""
from math import exp, pi, sqrt, fsum, isclose

weights = [(0.1834346424956498,0.3626837833783620),
           (0.5255324099163290,0.3137066458778873),
           (0.7966664774136267,0.2223810344533745),
           (0.9602898564975363,0.1012285362903763)]


def evaluate(a,b,nu,c,k,t,n=8):
    rate = k*2*nu/b**2
    def speed(s):
        return c*b/s**2*exp(-b*b/s)
    def power(v):
        s = a+4*nu*v
        vel = speed(s)
        traction = -2*b*vel*nu/s
        return -2*pi*b*vel*traction
    step = t/(2*n)
    def sample(i,y):
        v = step*(2*i+1+y)
        return power(v)*exp(-rate*(t-v))
    j = step*fsum(wt*(sample(i,x)+sample(i,-x))
                  for i in range(n) for x,wt in weights)
    s = a+4*nu*t
    vel = speed(s)
    slope = power(t)-rate*j+8*nu*(b*b-2*s)*j/s**2
    return j,vel*vel*j,slope


def best(a,b,nu,c,k,n=8):
    start,end = 0,2*b*b/(2*nu)
    val = lambda t:evaluate(a,b,nu,c,k,t,n)[1]
    for _ in range(59):
        l,r=(2*start+end)/3,(start+2*end)/3
        if val(l)<val(r):
            start=l
        else:
            end=r
    return (start+end)/2


def cross(a,b,nu,c,k,n):
    t = (2*b*b/(1+sqrt(3))-a)/(4*nu)
    return evaluate(a,b,nu,c,k,t,n)[2]


def bisect(f,left,right):
    lo=f(left)
    assert lo*f(right)<0
    for _ in range(60):
        x = (left+right)/2
        if f(x)*lo>0:
            left=x
        else:
            right=x
    return (left+right)/2


def compare(n):
    refs=[(0,.38021116,.63221442),(1,.42216458,.57967011),
          (2,.45165673,.53848048),(4,.49213175,.47675891),
          (8,.53986362,.39684192),(16,.58820141,.30848663)]
    for k,expected_a,expected_t in refs:
        ratio=bisect(lambda a:cross(a,1.,.5,1.,k,n),.30,.70)
        peak=best(2.,2.,.5,1.,k,n)
        assert abs(ratio-expected_a)<1e-8 and abs(peak-expected_t)<1e-7
        assert abs(best(12.5,5.,1.25,-3.,k,n)/2.5-peak)<1e-7
        print(n,k,round(ratio,10),round(peak,9))
    threshold=bisect(lambda k:cross(2.,2.,.5,1.,k,n),4.,6.)
    assert abs(threshold-4.50722706)<1e-8
    return threshold


if __name__=="__main__":
    print("Panels, dimensionless loss, matching width ratio, reference peak")
    k1=compare(8)
    k2=compare(16)
    assert abs(k1-k2)<1e-10
    print("Reference loss at crossover",k2,"physical loss",k2/4)
    for t in [0.025,.4,1.0,3.,6.]:
        j,_,_=evaluate(2.,2.,.5,1.,0.,t,16)
        f=lambda x: (6+6*x+3*x*x+x**3)*exp(-x)
        assert isclose(j,pi/256*(f(4/(1+t))-f(4)),rel_tol=1e-11)
    print("Both integration resolutions and the zero-loss reference agreed.")
