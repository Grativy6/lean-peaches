"""Second calculation by 60-digit elimination in the ordinary real Fourier basis.

This is a numerical cross-check of the algebra and derivatives. It is not
used for the integer bounds, and it does not replace the covering proof.
"""
from decimal import Decimal as D, getcontext
from functools import lru_cache
from itertools import permutations
from math import factorial
from saddle import SD, DDOM, AXES, DS, DD, derivatives, geometry, degrees
from verify_layout import S,M,patterns

getcontext().prec = 60
PI=D("3.141592653589793238462643383279502884197169399375105820974945")
R=PI/180
SQ3=D(3).sqrt()


def require(bad_if_false, detail):
    if not bad_if_false:
        raise ArithmeticError(detail)


def near(x,y,tol=D("1e-42")):
    require(abs(x-y)<tol,(x,y))


@lru_cache(maxsize=16384)
def trig(x):
    t = ((x % (2*PI)+3*PI) % (2*PI))-PI
    y=-t*t
    c=s=D(0)
    for j in reversed(range(42)):
        c=c*y+1/D(factorial(2*j))
        s=s*y+1/D(factorial(2*j+1))
    return c,s*t


def cos(x):
    return trig(x)[0]


def sin(x):
    return trig(x)[1]


def evaluation(t):
    return (D(1),)+tuple(x for m in range(1,5) for x in trig(t*m))


def weights(t, layout):
    # Solve V^T w = v(t), with no polynomial-product formula.
    mat=[list(row) for row in zip(*(evaluation(theta) for theta in layout+(t,)))]
    for i in range(9):
        j=max(range(i,9),key=lambda r:abs(mat[r][i]))
        mat[i],mat[j]=mat[j],mat[i]
        pivot=mat[i][i]
        require(abs(pivot)>D("1e-12"),"bad node selection")
        mat[i]=[a/pivot for a in mat[i]]
        for k in range(9):
            if i!=k:
                a=mat[k][i]
                mat[k]=[x-a*y for x,y in zip(mat[k],mat[i])]
    return [row[-1] for row in mat]


def at_target(s,ds,cap):
    t = -s
    nodes=tuple(60*j*R for j in range(6))+tuple(120*j*R+d for j,d in enumerate(ds))
    w=weights(t,nodes)
    noise=sum(map(abs,w))
    residual=[f(5*t)-sum(y*f(5*angle) for y,angle in zip(w,nodes)) for f in [cos,sin]]
    fifth=sum(x*x for x in residual).sqrt()
    return noise+cap*fifth


def opposite(s,d,cap):
    t=s-PI/6
    u=PI/6-d
    first=1+2*SQ3*cos(t)-2*sin(t)*sin(3*t)
    band=2+2*SQ3*cos(t)+4*cos(t-u)+2*sin(t)*sin(3*u)
    return (first+cos(3*t)*band/cos(3*u))/3+4*cap*cos(3*t)*cos(3*(t-u)/2)


def check_derivatives(s,ds,cap):
    # Base lies in the exact interval enclosure being checked.
    terms=geometry(s,ds,cap)
    def midpoint(x):
        return D(sum(x))*30*R/M
    s0=midpoint(s)
    d0=[midpoint(d) for d in ds]
    h=D("1e-12")
    center=at_target(s0,d0,cap)
    if d0[0]==d0[1]==d0[2]:
        near(center,opposite(s0,d0[0],cap))
    for v in (*AXES,DD,DS,(1,1,1,1)):
        def sample(factor):
            return at_target(s0+factor*v[3],
                             [x+factor*y for x,y in zip(d0,v)],cap)
        plus,minus=sample(h),sample(-h)
        first=(plus-minus)/(2*h)
        second=(plus+minus-2*center)/(h*h)
        for a,test in zip(derivatives(terms,v),(first,second)):
            require(a.lo<=S*test<=a.hi,(v,test,a))


def check_orbits():
    representatives=set(patterns())
    seen=set()
    for triple in representatives:
        orbit={p for step in range(6) for sign in (-1,1)
               for p in permutations(tuple((step+sign*j)%6 for j in triple))}
        require(not orbit & seen,triple)
        seen.update(orbit)
    require(len(seen)==216, "incomplete orbit list")
    print("All 216 ordered gap choices have one of the seven representatives.")


def run():
    check_orbits()
    for cap in [0,1,5,10]:
        for test in ("1","23.1","30","39.7","59.9"):
            for offset in ("2","19.4","20","30","53"):
                t,d=D(test)*R,D(offset)*R
                near(at_target(t,[d]*3,cap),opposite(t,d,cap))
    print("100 opposite-gap scores agree with direct interpolation.")
    check_derivatives(SD,[DDOM]*3,5)
    check_derivatives(degrees(30),[degrees(30)]*3,0)
    for k in range(8):
        offsets=[degrees(str(26+((5*j+k)%9))) for j in range(3)]
        check_derivatives(degrees(str(29+k/4)),offsets,k%6)
    print("Two derivatives in six directions at 10 layouts agree with the interval formulas.")
    a,b=25+9*SQ3,35+11*SQ3
    k=2*(a+5)/(b+5*a+((b+5*a)**2-4*(a+5)*(b-25)).sqrt())
    rho=2*(a+10*k-b*k*k)/(27*(1-2*k+5*k*k))
    require(D("3.753350423")<rho<D("3.753350425"),rho)
    center=(7+4*SQ3)/3
    for cap in (rho-D("0.001"),rho,rho+D("0.001")):
        u=R/D(100)
        delta=opposite(PI/6+k*u,PI/6-u,cap)-(center+4*cap)
        require((delta>0)==(cap<=rho),delta)
        print("0.01 degree movement, r",str(cap)[:16],"witness change",f"{delta:.10E}")
    # Same signed profiles under the two readings + or - e times
    # the extremal interpolation signs, plus the unseen fifth wave.
    t=-D("31.84717")*R
    nodes=tuple(j*60*R for j in range(6))+tuple((20+120*j)*R for j in range(3))
    weights_t=weights(t,nodes)
    residual=[f(5*t)-sum(w*f(5*y) for w,y in zip(weights_t,nodes)) for f in [cos,sin]]
    length=sum(x*x for x in residual).sqrt()
    def wave(x):
        return 5*(cos(5*x)*residual[0]+sin(5*x)*residual[1])/length
    raw=[(1 if w>0 else -1)-wave(y) for w,y in zip(weights_t,nodes)]
    def field(x):
        return sum(w*y for w,y in zip(weights(x,nodes),raw))+wave(x)
    for x in nodes:
        near(abs(field(x)),D(1))
    near(field(t),at_target(-t,[20*R]*3,5))
    print("20 degree adverse pair, every reading within one, half separation",str(field(t))[:21])


if __name__=="__main__":
    run()
