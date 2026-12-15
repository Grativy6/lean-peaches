"""Independent checks of pressure, turn, timing, and the escaping-ring family.
All pass or fail decisions use exact fractions, except a separate quadrature.
Run with python3 -B check.py.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from math import comb, exp, fsum
from pathlib import Path
from hashlib import sha256

getcontext().prec=55


def check(cond,where):
    if not cond:
        raise ArithmeticError(where)


def inner(f,g,s):
    return sum(Q(c)*d / (2*(a+2*s)*(b+2*s)*(a+b+4*s))
               for c,a in f for d,b in g)


def turn(f,s,t):
    return sum(Q(c)*(t-s)/((a+2*s)*(a+2*t)) for c,a in f)


def rate(f,t,q):
    return fsum(float(c)/(a+2*t)**2*exp(-q/(a+2*t)) for c,a in f)


def simpson(f,a,b,n):
    step=(b-a)/n
    return step/3*(f(a)+f(b)+fsum((2 if i%2==0 else 4)*f(a+i*step) for i in range(1,n)))


def pencil():
    B=[(Q(1),2)]
    F=[(Q(-45,49),1),(Q(175,49),2),(Q(-108,49),4)]
    for f,expected in [(B,Q(1,35)),(F,Q(79,2744))]:
        p=inner(f,f,1)
        a=turn(f,1,Q(5,2))
        b=turn(f,Q(3,2),3)
        c=turn(f,Q(3,2),Q(5,2))
        check((p,a,b,c)==(Q(1,256),Q(3,56),Q(3,80),expected),"two-record collision")
        check(a+b-c==turn(f,1,3)==16*inner(B,f,1),"sharing")
        P=simpson(lambda q:.5*rate(f,1.,q)**2,0.,160.,32768)
        T=simpson(lambda t:rate(f,t,0.),1.,3.,2048)
        check(abs(P-float(p))<1e-12 and abs(T-float(a+b-c))<1e-12,"quadrature")
        slope=fsum(float(k)*(a-2)*exp(-4/(a+6))/(a+6)**3 for k,a in f)
        print("P",p,"I(1,5/2)",a,"I(3/2,3)",b,"overlap",c,"total",a+b-c,
              "radial slope",round(slope,11))
    for s in (Q(0),Q(1,2),Q(1),Q(3),Q(10)):
        for b in (Q(0),Q(1),Q(2),Q(3),Q(4),Q(7),Q(21)):
            H=[((1+2*s)*(1+2*b),1), (-(2+2*s)*(2+2*b),2)]
            k=-2*inner(B,H,s)/inner(H,H,s)
            G=B+[(k*a,u) for a,u in H]
            check(inner(B,B,s)==inner(G,G,s) and turn(B,s,b)==turn(G,s,b),"off clock")
            check((k==0)==(b==1+2*s),"zero line")
    print("35 starting-time and ending-time checks passed.")


def discrete():
    # All 2^10 subsets of the ten edges on five actual times.
    times=[Q(1),Q(3,2),Q(2),Q(5,2),Q(3)]
    pairs=[(i,j) for i in range(5) for j in range(i+1,5)]
    atoms=[Q(i,2) for i in range(1,6)]
    def row(i,j):
        s,t=times[i],times[j]
        return [turn([(Q(1),a)],s,t) for a in atoms]
    def rank(rows):
        basis={}
        for r in rows:
            for j in range(5):
                if r[j]:
                    if j in basis:
                        r=[a-r[j]*b for a,b in zip(r,basis[j])]
                    else:
                        basis[j]=[a/r[j] for a in r]
                        break
        return len(basis)
    result=[0,0]
    for mask in range(1<<10):
        edges=[p for k,p in enumerate(pairs) if mask>>k & 1]
        seen={0}
        for _ in range(5):
            for i,j in edges:
                if i in seen or j in seen:
                    seen.update([i,j])
        rows=[row(*p) for p in edges]
        predicted=rank(rows)==rank(rows+[row(0,4)])
        check((4 in seen)==predicted,"graph vs independent rational rank")
        result[int(predicted)]+=1
    print("endpoint graphs disconnected / connected",result)


def dec(q):
    return D(q.numerator)/q.denominator


def ring():
    # Exact pressure at time 3. L=4*sqrt(m), amplitude 1/32.
    # Choose squares so the pressure and overlap ratios are rational.
    for n in [8,16,32,64,128]:
        m=n*n
        L=4*n
        d=Q(16**m,2*m*comb(4*m,2*m))
        c=Q(L*4**m,6*m*comb(4*m,m))
        # Squared ratio of the matched turn after normalizing the pressure.
        ratio2=(1+c)**2/(1+2*c+d)
        check(0<ratio2<1 and ratio2>1-d,"attenuation")
        check(Q(L*L,2*m)>6,"positive initial widths")
        if m<=64:
            params=[(Q(L*L,m+i),Q((-1)**i*4**m*comb(m,i),32*L))
                    for i in range(m+1)]
            H=[(x*w*w,w-6) for w,x in params]
            B=[(Q(1),2)]
            check(inner(H,H,3)*2048==d,"finite pressure sum vs beta")
            check(inner(B,H,3)*2048==c,"finite overlap vs beta")
        print("terms added",m+1,"L",L,"all peak radii above",L//8,
              "relative turn shortfall",f"{1-dec(ratio2).sqrt():.9f}")


if __name__=="__main__":
    pencil()
    discrete()
    ring()
    print("check.py",sha256(Path(__file__).read_bytes()).hexdigest())
