"""Direct trigonometric and determinant controls using the Python standard library.
These floating-point tests do not supply the global lower bounds.
"""
from cmath import exp
from math import cos, fsum, pi, prod, radians, sin, sqrt
from random import Random

rng = Random(264060019)


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


def fixture():
    old=[k*pi/3 for k in range(6)]
    for a in (radians(12),radians(19.3953),pi/6,radians(41)):
        def hidden(t):
            return (sin(4*t)+sin(2*t)-sin(5*t-3*a)-sin(t+3*a))/2
        check(max(abs(hidden(t)) for t in old+[a+2*k*pi/3 for k in range(3)])<1e-13,
              "equilateral")
        # DFT with 16 samples, independent of these nine nodes.
        check(abs(fsum(hidden(k*pi/8)*sin(k*pi/2) for k in range(16))/8-.5)<1e-13,
              "fourth coefficient")
    angles=[radians(x) for x in [12,77,161]]
    def mask(t):
        s=0
        for a,b,c in (angles,angles[1:]+angles[:1],angles[2:]+angles[:2]):
            s+=cos(a)*sin(t-b)*sin(t-c)/(sin(a-b)*sin(a-c))
        return sin(3*t)*(cos(t)-s)
    check(max(abs(mask(t)) for t in old+angles)<1e-13,"three singles")
    print("Four equilateral fixtures and one uneven triple admit a hidden sign.")
    d=.1/sqrt(32.83)
    t=radians(15)
    rays=[t,0,pi/3,-pi/3]
    costs=[41.11,38.64,19.77,16.06]
    w=[1,-(1+sqrt(3))/3,-1/3,(sqrt(3)-1)/3]
    check(abs(2*sum(costs)+32.83-263.99)<1e-10, "spending")
    worst=1e10
    for sign in [-1,1]:
        for i in range(33):
            a=d*(i-16)/16
            # Each lower wave and each odd order is free, including one above degree five.
            def trial(x):
                return (10+3*cos(2*x)+4*sin(2*x)+(cos(4*x)+sign*sin(4*x))/2
                        +5*sin(x)+6*cos(3*x)+23*sin(5*x+.3)+16*cos(13*x))
            pairs=[]
            for z,wt,j in zip(rays,w,costs):
                noise=-sign*(1 if wt>0 else -1)/sqrt(j)
                pairs.append((trial(z+a)+noise + trial(z+pi+a)+noise)/2)
            ans=sum(q*y for q,y in zip(w,pairs))
            check(sign*ans>0, "guarantee")
            worst=min(worst,sign*ans)
    print("66 common-turn trials under adverse noise. Smallest signed contrast",f"{worst:.10f}")


def matrix_det(rows):
    a=[list(row) for row in rows]
    result=1.
    for i in range(len(a)):
        k=max(range(i,len(a)),key=lambda j:abs(a[j][i]))
        if i!=k:
            result=-result
            a[k],a[i]=a[i],a[k]
        pivot=a[i][i]
        if abs(pivot)<1e-15:
            return 0.
        result*=pivot
        for j in range(i+1,len(a)):
            ratio=a[j][i]/pivot
            for l in range(i+1,len(a)):
                a[j][l]-=ratio*a[i][l]
    return result


def moment_check(ts, weights, energies, n):
    z=[exp(1j*x) for x in ts]
    moment=lambda k:sum(w*u**k for w,u in zip(weights,z))
    check(max(abs(moment(k)) for k in range(1-n,n))<1e-10, "low moments")
    mu=abs(moment(n))
    def det(factors):
        return matrix_det([[sum(w*u**(r-s) for w,u in zip(factors,z))
                            for s in range(n)] for r in range(n)])
    signed=det([w*u**n for w,u in zip(weights,z)])
    full=det([abs(w) for w in weights])
    check(abs(signed-moment(n)**n)<1e-8*max(1,abs(full)), "triangular determinant")
    check(abs(signed)<=abs(full)+1e-10, "absolute determinant")
    for sign in [-1,1]:
        p=[max(0,sign*w) for w in weights]
        top=prod(sorted((e for e,a in zip(energies,p) if a>0),reverse=True)[:n])
        g=[w/sqrt(e) for w,e in zip(p,energies)]
        check(abs(det(p)*2**n-full)<1e-8*max(1,abs(full)), "moment split")
        check(abs(det(g))+1e-10>=abs(det(p))/sqrt(top), "subset product")
        check(abs(det(g))<=sum(g)**n+1e-10,"diagonal")
    lower=mu/prod(sorted(energies,reverse=True)[:2*n])**(1/(4*n))
    target=sum(abs(w)/sqrt(e) for w,e in zip(weights,energies))
    check(lower<=target+1e-10,"geometric mean bound")
    return target-lower


def controls():
    total=0
    for n in range(1,9):
        t=[(j+.5)*pi/n for j in range(2*n)]
        r=moment_check(t,[(-1)**j/n for j in range(2*n)],[3.5]*(2*n),n)
        check(abs(r)<1e-10,"equality on a regular array")
        for _ in range(6):
            # Superpose null vectors on two overlapping irregular 2n-point sets.
            a=[(j+rng.uniform(-.2,.2))*2*pi/(2*n+1) for j in range(2*n+1)]
            w=[0.]*(2*n+1)
            for offset in [0,1]:
                sub=a[offset:offset+2*n]
                scale=rng.uniform(.6,1.3)
                for i,t0 in enumerate(sub):
                    w[offset+i]+=scale/prod(sin((t0-t1)/2) for j,t1 in enumerate(sub) if j!=i)
            norm=sum(map(abs,w))
            gap=moment_check(a,[u/norm for u in w],[rng.uniform(1.,18.) for _ in a],n)
            check(gap>0,"uneven control")
            total+=1
    print(total,"irregular arrays and eight regular equality cases passed.")


if __name__=="__main__":
    fixture()
    controls()
