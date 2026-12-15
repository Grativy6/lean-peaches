"""Rational controls on the pressure-rank result.
Coordinates are angular speeds in squared radius q, viscosity 1/2.
Run with python3 -B check.py.
"""
from fractions import Fraction as Q
from decimal import Decimal as D, getcontext
from pathlib import Path
from hashlib import sha256
getcontext().prec=55


def require(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def dec(x):
    return D(x.numerator)/x.denominator


def coeffs(n):
    """Coefficients of 2y D_m(2 theta)/n, sin(theta)=2y-1."""
    require(n%2==1,"odd count")
    m=(n-1)//2
    prev=[0]*n
    curr=[1]+[0]*(n-1)
    total=curr[:]
    for j in range(1,m+1):
        prod=[0]*n
        # cos(2 theta)=-1+8y-8y^2
        for i,z in enumerate(curr):
            if z:
                prod[i]-=z
                prod[i+1]+=8*z
                prod[i+2]-=8*z
        if j>1:
            prod=[2*a-b for a,b in zip(prod,prev)]
        total=[x+2*a for x,a in zip(total,prod)]
        prev,curr=curr,prod
    return [Q(2*a,n) for a in total]


def mass(n):
    return (Q(2*n)+4*sum(Q((-1)**(k-1)*(n-k),4*k*k-1) for k in range(1,n)))/(n*n)


def well(f,g,t):
    return sum(x*y/(2*(u+2*t)*(v+2*t)*(u+v+4*t)) for x,u in f for y,v in g)


def family(n,L):
    b=coeffs(n)
    require(sum(x*Q(1,2)**i for i,x in enumerate(b,1))==1,"pulse value")
    P=sum(a*z/(i+j) for i,a in enumerate(b,1) for j,z in enumerate(b,1))
    require(P==mass(n),"integral")
    A=Q(1,32)
    F=[(A*x*Q(L**3,i*i),Q(L*L,i)-6) for i,x in enumerate(b,1)]
    B=[(Q(1),Q(2))]
    require(min(a for _,a in F)>0,"width")
    require(well(F,F,3)==A*A*P/2,"pressure at 3")
    d=256*well(F,F,1)
    c=256*well(F,B,1)
    require(d>=P/8 and c*c<=d,"decay and Cauchy")
    ratio=(1+c)**2/(1+2*c+d)
    require(1+c>0 and (1-Q(1,5*n))**2<ratio<1,"pressure match and turn")
    require(c<1 and 1+2*c+d>0,"normalization")
    require(2*Q(1,32)/16 + Q(19,1000) < Q(4,5)/32,"velocity contrast")
    return d,c,ratio


def examples():
    print("columns including reference | L | all peaks beyond | relative turn shortfall | n * mass")
    for n in (1,3,7,15,31,63):
        L=64*(n+1)
        d,c,r=family(n,L)
        print(n+1,L,L//16,f"{1-dec(r).sqrt():.10f}",f"{n*dec(mass(n)):.9f}")
    # Keep four total widths while moving out.
    print("four widths, larger radii at the same turn tolerance")
    for L in (64,256,4096):
        _,_,r=family(3,L)
        print(L//16,f"{1-dec(r).sqrt():.10f}")

def inverse(G):
    a=[r[:]+[Q(i==j) for j in range(len(G))] for i,r in enumerate(G)]
    for i in range(len(G)):
        require(a[i][i]>0,"positive Gram pivot")
        a[i]=[q/a[i][i] for q in a[i]]
        for j in range(len(G)):
            if j!=i:
                a[j]=[q-a[j][i]*p for q,p in zip(a[j],a[i])]
    return [r[len(G):] for r in a]


def gram():
    # Exact norm of point evaluation at q=log(1+1/m) for integer rates.
    # Upper-bound that q by 1/m. All exponentials at q are rational.
    count=0
    for rates in ([1],[1,3,8],[1,2,3,4],[2,5,7,9,17],list(range(300,309))):
        n=len(rates)
        G=[[Q(1,a+b) for b in rates] for a in rates]
        inv=inverse(G)
        require(sum(G[i][j]*inv[j][i] for i in range(n) for j in range(n))==n,
                "integrated envelope")
        for m in (1,3,10,40,120,300,500):
            v=[Q(m,m+1)**a for a in rates]
            w=[sum(x*y for x,y in zip(r,v)) for r in inv]
            kernel=sum(x*y for x,y in zip(w,v))
            cost=sum(x*y*z for x,r in zip(w,G) for y,z in zip(r,w))
            require(0<kernel<n*m and cost==kernel,"point evaluation bound")
            count+=1
    print(count,"exact Gram checks including nine consecutive rates near 300")


def loss():
    for c,a in (([1,-1],[1,2]),([3,-7,12],[1,5,11]),([1,-2,1],[1,1,1]),
                ([4000001,-8000000,4000000],[Q(999,1000),1,Q(1001,1000)])):
        for t in (Q(0),Q(1,2),Q(1),Q(3)):
            w=[u+2*t for u in a]
            rate=Q(0)
            price=Q(0)
            axis=sum(Q(x)/s**2 for x,s in zip(c,w))
            for x,s in zip(c,w):
                for y,r in zip(c,w):
                    # Differentiate 1/(2sr(s+r)) with ds=dr=2.
                    rate-=Q(x*y)/(2*s*r*(s+r))*(2/s+2/r+4/(s+r))
                    price+=Q(2*x*y)/(s*r*(s+r)**2)
            require(rate==-(axis*axis)-price and rate<=0 and price>=0,
                    "pressure loss")
    print("16 rational time derivatives checked, including signed cancellations")


if __name__=="__main__":
    examples()
    gram()
    loss()
    print("check.py",sha256(Path(__file__).read_bytes()).hexdigest())
