"""Cross-check the six time profiles by direct squaring.
Only the public coefficients are read from certificate.py. This pass
integrates the Laurent polynomial including its inverse-square terms
and the whole spatial tail, without the integrated-by-parts formula.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from certificate import table,knots,rates,long,require

getcontext().prec=70


def dec(x):
    return D(x.numerator)/x.denominator


def sum_on(low,high,coeff):
    result=Q(0)
    for n,v in coeff.items():
        if not v:
            continue
        require(n!=-1,"logarithmic term")
        result+=v*(high**(n+1)-low**(n+1))/(n+1)
    return result


def pieces():
    # G(q) = A + B*q^2 + C*q^3 has derivative q*phi(q).
    # A includes the complete primitive over the earlier intervals.
    running=[Q(0) for _ in rates]
    for j in range(len(knots)-1):
        l,h=knots[j:j+2]
        y=[]
        for i,k in enumerate(rates):
            L,R=Q(table[i][j],10**7),Q(table[i][j+1],10**7)
            m=(R-L)/(h-l)
            b=R-m*h
            u=running[i]-b*l*l/2-m*l**3/3
            running[i]=u+b*h*h/2+m*h**3/3
            y.append((b,m,u))
        yield l,h,y
    yield knots[-1],None,[(0,0,v) for v in running]


def norm_square(sign,T):
    # sign = 1 gives q phi' + H/(2q), sign = -1 gives q phi' - H/(2q).
    total=D(0)
    for lo,hi,p in pieces():
        row=[]
        for k,(b,m,v) in zip(rates,p):
            # f'_time=-k f. All coefficients are rational.
            row.append({-1:-sign*k*v/2,1:m-sign*k*b/4,2:-sign*k*m/6})
        for i,(x,r) in enumerate(zip(rates,row)):
            for j,(y,s) in enumerate(zip(rates,row)):
                poly={}
                for e,f in r.items():
                    for l,g in s.items():
                        poly[e+l]=poly.get(e+l,0)+f*g
                if hi is None:
                    require(all(not w for n,w in poly.items() if n!=-2),"tail")
                    integrand=poly[-2]/lo
                else:
                    integrand=sum_on(lo,hi,poly)
                total+=dec(integrand/(x+y))*(-dec(x+y)*T).exp()
    return total


def terminal(t):
    value=D(0)
    for lo,hi,segments in pieces():
        if hi is None:
            continue
        a=sum(dec(b)*(-dec(k)*t).exp() for k,(b,m,v) in zip(rates,segments))
        b=sum(dec(m)*(-dec(k)*t).exp() for k,(u,m,v) in zip(rates,segments))
        l,h=dec(lo),dec(hi)
        value+=a*a*(h*h-l*l)/2+2*a*b*(h**3-l**3)/3+b*b*(h**4-l**4)/4
    return value


def initial():
    v=D(0)
    for lo,hi,segments in pieces():
        if hi is None:
            continue
        # Endpoint antiderivative for q*(a+bq)*exp(-q/2).
        a=sum(dec(u) for u,m,c in segments)
        b=sum(dec(m) for u,m,c in segments)
        F=lambda t: -2*(-t/2).exp()*(a*(t+2)+b*(t*t+4*t+8))
        v+=F(dec(hi))-F(dec(lo))
    return v


if __name__=="__main__":
    lhs=initial()
    cost=norm_square(1,D(0))
    _,l,n,_,_,d=long()
    require(D(l.a)<=lhs*10**28<=D(l.b),"initial")
    require(D(d.a)<=cost*10**28<=D(d.b),"direct square")
    print("direct pairing",f"{lhs:.16f}","direct cost",f"{cost:.16f}")
    for T in map(D,["0","0.02","0.25","1","1.75","5"]):
        defect=abs(norm_square(1,T)-norm_square(-1,T)-terminal(T))
        require(defect<D("1e-57"),"tail check")
        print("time",str(T),"tail identity absolute error",f"{defect:.3E}")
    print("direct.py",sha256(Path(__file__).read_bytes()).hexdigest())
