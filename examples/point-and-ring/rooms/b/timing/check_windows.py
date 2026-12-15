"""Numerical controls. The exact 1,0,1 proof is BoardWindows.lean.
Uses physical-time quadrature and direct minimization, separately from
the closed charge and angle-balance equation in Lean. No plotting packages.
"""
from hashlib import sha256
from math import cos, sin, radians, degrees, sqrt, exp, pi, acos, isclose
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
COMMON = HERE.parents[1]/"shared"
sys.path.insert(0, str(COMMON))
from physical_check import evaluate

H = 0.00093
SIGMA = 0.01
PRIOR = radians(6.8)
INITIAL = exp(-2)/2


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def minimize(f, left, right):
    for _ in range(55):
        a, b = (2*left+right)/3, (left+2*right)/3
        if f(a) < f(b):
            right = b
        else:
            left = a
    return (left+right)/2


def zero(f, lo, hi):
    a, b = f(lo), f(hi)
    require(a*b < 0, (a,b))
    for _ in range(48):
        x = (lo+hi)/2
        if a*f(x) > 0:
            lo = x
        else:
            hi = x
    return (lo+hi)/2


def probe(u, d):
    return (4*H/u/(cos(4*d)-sin(4*d)))**2


def read(t, alpha=0., k=0., prior=PRIOR):
    j, ju2, slope = evaluate(2., 2., .5, 1., k, t, 12)
    u = sqrt(ju2/j)
    s = SIGMA*(INITIAL/u)**alpha
    pay = lambda d: (s/d)**2 + probe(u,d)
    d = minimize(pay, 0., pi/16)
    bill = pay(d)
    x = 4/(1+t)
    L = x*(4-x)/4
    r = (s/d)**2/bill
    signed = slope/(j*L) + (1-alpha)*r
    return j/probe(u,prior), j/bill, j, probe(u,prior), bill, d, r, signed


def main():
    print("Python",sys.version.split()[0])
    print("physical_check.py",sha256((COMMON/"physical_check.py").read_bytes()).hexdigest())
    print("time   charge      old bill    paid bill   angle(rad) reference/bill  possible")
    for t, want in [(0.63,(1,0)),(0.75,(0,0)),(0.86,(0,1))]:
        free, buy, j, old, new, d, r, _ = read(t)
        require((free>1,buy>1)==want, t)
        print(f"{t:.2f}   {j:.9f} {old:.9f} {new:.9f} {d:.9f} {r:.9f}       {max(want)}")
        shape = lambda x: (6+6*x+3*x*x+x**3)*exp(-x)
        require(abs(j-pi/256*(shape(4/(1+t))-shape(4))) < 1e-13, j)
        if t == .75:
            require(.0905 < d < .09068, d)
        if t == .86:
            require((SIGMA/.089)**2 + probe(2*exp(-2/(1+t))/(2+2*t)**2,.089) < j, t)
    keep = lambda t: read(t)[0]-1
    pay = lambda t: read(t)[1]-1
    e1,e2 = zero(keep,.3,.63),zero(keep,.63,.75)
    p1,p2 = zero(pay,.75,.86),zero(pay,.86,1.2)
    print("Old opens and closes",f"{e1:.10f}",f"{e2:.10f}")
    print("Paid opens and closes",f"{p1:.10f}",f"{p2:.10f}")
    require(e1<.63<e2<.75<p1<.86<p2, "order")
    t0 = minimize(lambda t: -keep(t), .3, .9)
    def prior_limit(t):
        _, ju2, _ = evaluate(2., 2., .5, 1., 0., t, 16)
        return degrees(acos(4*H/sqrt(2*ju2))-pi/4)/4
    lower, upper = prior_limit(p1),prior_limit(t0)
    print("Separation and disappearance, degrees",f"{lower:.10f}",f"{upper:.10f}")
    require(6.75<lower<6.76 and 6.82<upper<6.83, "angle")
    for i in range(670,686):
        angle = radians(i/100)
        pattern = "".join("1" if max(read(t,prior=angle)[:2])>1 else "0"
                          for t in (.63,.75,.86))
        require(pattern == ("111" if i<=678 else "101" if i<=682 else "001"), (i,pattern))
    print("All 16 dial settings agree with the three probe-time controls.")
    print("k alpha time maximizing paid ratio, paid ratio, reference fraction of bill")
    for k in (0.,2.,8.):
        prev = 10
        for alpha in (0.,.5,1.,2.):
            result = lambda t: read(t,alpha,k)
            t = minimize(lambda t: -result(t)[1],.05,1.6)
            actual = result(t)
            require(t<prev and abs(actual[-1])<2e-6,(k,alpha,t,actual[-1]))
            prev = t
            if alpha == 1:
                free_t = minimize(lambda t: -result(t)[0],.05,1.6)
                require(isclose(t,free_t,abs_tol=1e-6), (free_t,t))
            print(f"{k:1.0f} {alpha:3.1f}   {t:.7f}  {actual[1]:.8f}  {actual[6]:.8f}")
    print("The last table compares margins. A ratio at or below 1 cannot buy a guarantee.")


if __name__ == "__main__":
    main()
