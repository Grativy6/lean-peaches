"""Numerical cross-checks of the planar swirl. Python 3, standard library only.

The checks start from Cartesian velocities, then use finite differences,
quadrature and a numerical search. They do not read the browser's output.
"""
from math import exp, pi, sqrt, isclose, fsum, isfinite
import argparse
import json


def field(C, s, x, y):
    w = C * exp(-(x*x + y*y)/s) / (s*s)
    return -y*w, x*w, -s*w*w/4


def require(test, what):
    if not test:
        raise ArithmeticError(what)


def near(got, expected, tol=2e-7):
    require(isfinite(got) and isclose(got, expected, rel_tol=tol, abs_tol=2e-11),
            (got, expected))


def approx_jac(C, s, x, y, h):
    a, b = field(C, s, x+h, y), field(C, s, x-h, y)
    c, d = field(C, s, x, y+h), field(C, s, x, y-h)
    return [(a[j]-b[j])/(2*h) for j in range(3)], [(c[j]-d[j])/(2*h) for j in range(3)]


def pde(C, s, nu, x, y):
    h = sqrt(s)*.0002
    a, b = approx_jac(C, s, x, y, h)
    vel = field(C, s, x, y)
    require(abs(a[0]+b[1])<1e-7, "divergence")
    for j in [0, 1]:
        lap = fsum([field(C, s, x+u, y+v)[j] for u,v in
                    [(h, 0),(-h, 0),(0, h),(0, -h)]]+[-4*vel[j]])/h**2
        dt = (field(C, s+4*nu*h, x, y)[j]-field(C, s-4*nu*h, x, y)[j])/(2*h)
        diff = dt + a[j]*vel[0] + b[j]*vel[1] + [a,b][j][2] - nu*lap
        require(abs(diff)<2e-7, ("PDE",x,y,j,diff))


def shell(C, s, r):
    # Evaluate all four Cartesian gradient entries on an oblique ray.
    x, y = .6*r, .8*r
    u, v, _ = field(C, s, x, y)
    (ux,vx,_), (uy,vy,_) = approx_jac(C, s, x, y, sqrt(s)*1e-5)
    grad = ux**2 + uy**2 + vx**2 + vy**2
    shear = 2*ux**2 + 2*vy**2 + (uy+vx)**2
    flux = -2*pi*(2*x*ux*u + (x*v+y*u)*(uy+vx) + 2*y*vy*v)
    return pi*r*(u*u+v*v), 2*pi*r*grad, 2*pi*r*shear, flux


def radial(C, s, lower=0., count=4096):
    stop = 8*sqrt(s)
    h = (stop-lower)/count
    rows = [shell(C, s, lower+i*h) for i in range(count+1)]
    return [h/3*fsum((1 if i in (0,count) else 2 if i%2 == 0 else 4)*row[j]
                      for i,row in enumerate(rows)) for j in range(3)]


def cumulative(C, a, nu, r):
    # Time substitution t = x/(1-x) with the endpoints filled by continuity.
    def value(x):
        if x == 1:
            return 0.
        s = a + 4*nu*x/(1-x)
        return nu*shell(C,s,r)[3]/(1-x)**2
    n = 8192
    return fsum((1 if i in (0,n) else 2 if i%2==0 else 4)*value(i/n)
                for i in range(n+1))/(3*n)


def check(C, a, nu, t):
    s = a+4*nu*t
    for pt in [(0,0),(.6,.8),(1.2,-.7),(2.,0.)]:
        pde(C,s,nu,*pt)
    lo, hi = 0., 5*sqrt(s)
    speed = lambda r: abs(field(C,s,r,0.)[1])
    for _ in range(80):
        b, d = (2*lo+hi)/3, (lo+2*hi)/3
        if speed(b)<speed(d):
            lo=b
        else:
            hi=d
    R = (lo+hi)/2
    V = speed(R)
    near(R, sqrt(s/2))
    near(V, abs(C)*sqrt(s/2)*exp(-.5)/s**2)
    E, grad, sym = radial(C,s)
    near(E, pi*C**2/(8*s**2))
    near(grad, pi*C**2/s**3)
    near(sym, grad)
    near(E, pi*exp(1)*R**2*V**2/2)
    near(field(C,s,1.,0.)[1]*s**2*exp(1/s), C)
    out, _, dissip = radial(C,s,2.)
    F = nu*shell(C,s,2.)[3]
    z = 8/s
    near(out, E*(1+z)*exp(-z))
    near(F, nu*grad*z*z*exp(-z))
    near(F-nu*dissip, nu*grad*exp(-z)*(z*z/2-z-1))
    # The dye at r=1 has angular velocity equal to the signed speed there.
    angle = t*fsum(field(C,a+4*nu*t*(i+.5)/8192,1,0)[1] for i in range(8192))/8192
    near(angle, C*(exp(-1/s)-exp(-1/a))/(4*nu))
    return dict(C=C, a=a, nu=nu, t=t, R=R, V=V, E=E, gradient=grad,
                angle=angle, exterior=out, rate=F-nu*dissip, power=F,
                seen_at_002=V>=.02)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json",action="store_true")
    args=parser.parse_args()
    rows=[check(C,2.,.5,t) for C in [1,2,-1] for t in [0.,3.]]
    turn=2*sqrt(3)-3
    e0=rows[0]["E"]
    best=check(1.,2.,.5,turn)
    require(abs(best["rate"])<1e-10, best)
    require(rows[0]["rate"]>0 and rows[1]["rate"]<0,"directions")
    require(all(row["seen_at_002"] == (row["t"] == 0 or row["C"] == 2) for row in rows), "threshold")
    near(rows[1]["E"]/e0,1/16)
    near(rows[2]["E"]/e0,4)
    near(rows[1]["angle"],-rows[5]["angle"])
    transfer=[]
    for a in [2.,.5,.125,.03125]:
        C=a/2
        z=8/a
        closed=pi*C*C/(16*2**4)*(6-(6+6*z+3*z*z+z**3)*exp(-z))
        got=cumulative(C,a,.5,2.)
        near(got,closed)
        near(got,cumulative(C,a,1.5,2.))
        require(got/e0<=3*a*a/16+1e-10, (a,got))
        transfer.append(dict(a=a,C=C,work=got,fraction=got/e0,cap=3*a*a/16))
    report=dict(snapshots=rows,turn=best,transfer=transfer)
    if args.json:
        print(json.dumps(report,indent=2,allow_nan=False))
    else:
        for v in rows:
            print("C={C:+d} t={t:.0f} R={R:.6f} V={V:.6f} E={E:.7f} exterior={exterior:.7f}".format(**v))
        print(f"Exterior peaks at t={turn:.7f}, up {best['exterior']/rows[0]['exterior']-1:.3%}")
        print("Lifetime work through radius two, as a fraction of starting energy")
        for v in transfer:
            print("a={a:g}  {fraction:.6%}  bound {cap:.6%}".format(**v))


if __name__=="__main__":
    main()
