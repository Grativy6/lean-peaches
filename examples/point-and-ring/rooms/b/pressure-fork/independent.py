"""Numerical control separate from the interpolation and interval proof.

Solve four nonlinear physical readouts in the original starting strengths.
Bisect the fifth reading in x, then solve the speed stationary equation.
Only Python's Decimal and the measured pressure and turn formulas are used.
"""
from decimal import Decimal as D,localcontext


def linear(A):
    mat=[v.copy() for v in A]
    for i in range(4):
        k=max(range(i,4),key=lambda j:abs(mat[j][i]))
        mat[i],mat[k]=mat[k],mat[i]
        v=mat[i][i]
        assert v
        mat[i]=[x/v for x in mat[i]]
        for j in range(4):
            if i!=j:
                v=mat[j][i]
                mat[j]=[x-v*y for x,y in zip(mat[j],mat[i])]
    return [row[-1] for row in mat]


def turn(A,c,s,t):
    return sum(z*(t-s)/((a+2*s)*(a+2*t)) for a,z in zip(A,c))


def pressure(A,c,s):
    u=[x+2*s for x in A]
    return sum(a*b/(2*x*y*(x+y)) for a,x in zip(c,u) for b,y in zip(c,u))


def marks(A,c):
    return [pressure(A,c,t) for t in (0,1,T)]+[turn(A,c,0,T),turn(A,c,3,M)]


def fit(x):
    A=[D(2),D(6),D("2.5"),D(7),x*x]
    c=[D(1),D(0),D(0),D(0),2*x**3/D(10**6)]
    for _ in range(20):
        rows=[]
        for t in (0,1):
            u=[a+2*t for a in A]
            gradient=[sum(b/(v*w*(v+w)) for b,w in zip(c,u)) for v in u[:4]]
            rows.append(gradient+[pressure([D(2)],[D(1)],t)-pressure(A,c,t)])
        for s,t in [(D(0),T),(D(3),M)]:
            rows.append([(t-s)/((a+2*s)*(a+2*t)) for a in A[:4]]+
                        [turn([D(2)],[D(1)],s,t)-turn(A,c,s,t)])
        step=linear(rows)
        for j,val in enumerate(step):
            c[j]+=val
        if max(map(abs,step))<D("1e-54"):
            break
    errors=[l-r for l,r in zip(marks(A,c),marks([D(2)],[D(1)]))]
    assert max(abs(errors[i]) for i in (0,1,3,4))<D("1e-56")
    return A,c,errors


def bisect(a,b,F,n):
    low=F(a)
    assert low*F(b)<0
    for _ in range(n):
        mid=(a+b)/2
        if F(mid)*low>0:
            a=mid
        else:
            b=mid
    return (a+b)/2


def derivative(A,c,r):
    return sum(z/(a+6)**2*(1-2*r*r/(a+6))*(-r*r/(a+6)).exp() for a,z in zip(A,c))


if __name__=="__main__":
    with localcontext() as ctx:
        ctx.prec=75
        T,M=D("1.25"),D("3.5")
        x=bisect(D(15),D(25),lambda x:fit(x)[2][2],146)
        A,c,errors=fit(x)
        root=bisect(D(2),D("2.00001"),lambda y:derivative(A,c,y),110)
        print("x",f"{x:.18f}","starting widths and strengths (rounded)")
        for a,z in zip(A,c):
            print(f"{a:.18f}",f"{z:.18f}")
        print("largest residual of five marks in 75-digit solve",f"{max(map(abs,errors)):.4E}")
        print("speed derivative at 2",f"{derivative(A,c,D(2)):.12E}")
        print("peak radius",f"{root:.17f}")
        assert max(map(abs,errors))<D("1e-50")
        assert D("2.000001")<root<D("2.000002")
