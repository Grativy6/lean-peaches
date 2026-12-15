"""Independent arithmetic for the nine-gauge comparison and its extensions.
Bounds use exact rationals. Floats appear only in diagnostic().
"""
from fractions import Fraction as Q
from functools import cache
from math import factorial
import json


def check(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def atan_inv(n):
    t=Q(1,n)
    partial=sum((-1)**j*t**(2*j+1)/(2*j+1) for j in range(27))
    return partial-t**55/55,partial


def pi_bounds():
    # tan(4 atan(1/5) - atan(1/239)) = 1, with argument in (0,pi/2).
    a,b=atan_inv(5)
    c,d=atan_inv(239)
    lo,hi=16*a-4*d,16*b-4*c
    p=Q(31415926535897932384626,10**22)
    check(p<lo<hi<p+Q(1,10**22),"Machin bracket")
    return p,p+Q(1,10**22)


def outward(x,y,digits):
    check(x<=y,"interval")
    m=10**digits
    return Q((m*x)//1,m),Q(-((-m*y)//1),m)


def show(p,digits=10):
    def dec(n):
        k=int(n*10**digits)
        return ("-" if k<0 else "")+str(abs(k)//10**digits)+"."+str(abs(k)%10**digits).zfill(digits)
    return [dec(x) for x in outward(*p,digits)]


@cache
def cosine(r):
    r%=2
    if r>1:
        r=2-r
    a,b=pi_bounds()
    x=a*r
    # Taylor polynomial through degree 35. The 36th derivative has magnitude <= 1.
    c=sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(18))
    err=x**36/factorial(36)+(b-a)*r
    return outward(c-err,c+err,16)


def root(x,n):
    lo,hi=Q(0),Q(2)
    check(0<x<hi**n,"root input")
    for _ in range(75):
        m=(lo+hi)/2
        if m**n<=x:
            lo=m
        else:
            hi=m
    return lo,hi


def porch():
    z,Z=root(Q(3),2)
    a,A=(2+4*z)/3,(2+4*Z)/3
    b=Q(5,3)
    l,h=root(2*b/A,3)[0],root(2*b/a,3)[1]
    check(1<l<h and h**2<2 and a+b/h>(8+2*Z)/3,"narrow-gap control")
    equal=(36*(a+b)**2,36*(A+b)**2)
    best=(4*(6+3*l*l)*(a+b/h)**2,4*(6+3*h*h)*(A+b/l)**2)
    cosines=[cosine(Q(j,9)) for j in range(1,5)]
    check(all(lo>0 for lo,hi in cosines),"positive secants")
    m=(1+2*sum(1/hi for lo,hi in cosines))/9
    M=(1+2*sum(1/lo for lo,hi in cosines))/9
    regular=(36*m*m,36*M*M)
    check(775<best[0]<best[1]<equal[0]<equal[1]<776 and 200<regular[0]<regular[1]<201,"whole budgets")
    return {"retained_equal":show(equal),"retained_optimized":show(best),"new_to_old_ratio":show((l*l,h*h)),
            "regular_9":show(regular),"regular_9_factor":show((m,M))}


def eighteen():
    # P(x) = 1 + k(x-u)(x+1), x=cos(2t).
    u,U=cosine(Q(1,9))
    v,V=cosine(Q(5,9))
    k,K=2/((U-v)*(1+V)),2/((u-V)*(1+v))
    check(0<k<K and -1<v<V<u<U<1,"P coefficient")
    for x,X in [(Q(1,2),Q(1,2)),cosine(Q(7,9))]:
        check(1+K*(x-U)*(X+1)>-1 and X<u and x>-1,"unsaturated node")
    p,q=1+2*k*(1-U),1+2*K*(1-u)
    low,high=72*p*p,72*q*q
    check(Q("114.707")<low<high<Q("114.708"),"18 threshold")
    return {"M18":show((p,q)),"cost18":show((low,high))}


def signs():
    # Use folded integer angles for the interpolation targets.
    for count,sel in [(12,[0,1,2,4,6,7,8,10,11]),(18,[0,2,4,6,9,11,13,15,17])]:
        check(sel[0]==0 and sel[-1]==count-1 and len(set(sel))==9,"subset")
        for i,j in enumerate(sel):
            angle=(2*j+1)%(6 if count==12 else 18)
            level=min(angle,(6 if count==12 else 18)-angle)
            # cos(4t) on the 12-gauge array, cos(2t) on the 18-gauge array.
            sign=({1:1,3:-1} if count==12 else {1:1,5:-1,9:1})[level]
            check(sign==(-1)**i,"alternation")


def lower(n):
    # At the four close counts use explicit cosine polynomials.
    coeffs={15:[5,12,26,205,1186],16:[0,0,0,0,1414],
            17:[17,38,54,114,1081],19:[9,99,31,17,1075]}
    if n in coeffs:
        c=coeffs[n]
        for j in range(n):
            intervals=[cosine(Q((2*j+1)*l,n)) for l in range(5)]
            lo,hi=(sum(weight*z[d] for weight,z in zip(c,intervals)) for d in (0,1))
            check(-1001<=lo<=hi<=1001,(n,j,"witness size"))
        peak=Q(sum(c),1001)
    else:
        # The affine cosine argument lies in [-1,1] off the largest gap.
        c=cosine(Q(1,n))[1]
        check(0<c<1,"gap")
        x=(3-c)/(1+c)
        peak=2*(2*x*x-1)**2-1
    price=4*n*peak**2
    check(price>Q("114.71"),(n,"not enough margin"))
    return show((price,price),6)[0]


def diagnostic():
    from math import cos,sin,pi,prod
    groups=[(9,list(range(9))),(12,[0,1,2,4,6,7,8,10,11]),(18,[0,2,4,6,9,11,13,15,17])]
    delta=0.
    for n,idx in groups:
        angles=[(2*j+1)*pi/n for j in idx]
        for z in range(-64,65):
            t=(pi/n)*z/64
            l=sum(abs(prod(sin((t-y)/2)/sin((x-y)/2) for y in angles if x!=y)) for x in angles)
            if n==9:
                target=(1+2*sum(cos(m*t)/cos(m*pi/9) for m in range(1,5)))/9
            if n==12:
                target=(1+4*cos(4*t))/3
            if n==18:
                u,v,x=cos(pi/9),cos(5*pi/9),cos(2*t)
                target=1+2*(x-u)*(x+1)/((u-v)*(v+1))
            delta=max(delta,abs(l-target))
    check(delta<1e-10,"product diagnostic")
    return delta


if __name__=="__main__":
    signs()
    costs={n:lower(n) for n in range(9,29) if n not in (12,18)}
    check(len(costs)==18 and Q(400,3)>115,"counts")
    print(json.dumps({**porch(),"cost12":"400/3",**eighteen(),
          "other_counts_downward_bounds":costs,"diagnostic_max_error":diagnostic()},indent=2))
