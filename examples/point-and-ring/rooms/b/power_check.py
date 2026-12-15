"""Finite and rational checks for Room B's adversarial angular readout.

Run with python3 -B power_check.py. No packages, network or disk writes.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import cos, sin, sqrt, atan, pi, degrees, radians, isclose

GRID = [0, pi/3, 2*pi/3]


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def close(x, y, label):
    require(isclose(x, y, rel_tol=2e-8, abs_tol=2e-8), (label, x, y))


def row(t):
    return [1, cos(2*t), sin(2*t), cos(4*t), sin(4*t)]


def independent(points):
    # Direct elimination for the target v, twice the sine-four coefficient.
    # The weights formula uses a different calculation.
    cols = [row(t) for t in points]
    mat = [list(r)+[target] for r, target in zip(zip(*cols), [0, 0, 0, 0, 2])]
    for j in range(5):
        idx = max(range(j, 5), key=lambda k: abs(mat[k][j]))
        mat[j], mat[idx] = mat[idx], mat[j]
        p = mat[j][j]
        require(abs(p) > 1e-11, ("singular", points))
        mat[j] = [x/p for x in mat[j]]
        for i in range(5):
            if i != j:
                mat[i] = [x-mat[i][j]*z for x, z in zip(mat[i], mat[j])]
    return [r[-1] for r in mat]


def formula(a, b):
    nodes = GRID+[a, b]
    weights = []
    for i, t in enumerate(nodes):
        divisor = 4
        for j, u in enumerate(nodes):
            if i != j:
                divisor *= sin(t-u)
        value = sin(t-a-b)/divisor
        weights.append(0.0 if abs(value) < 1e-12 else value)
    return weights


def budget(weights):
    cost = [abs(w)**(2/3) for w in weights]
    return sum(cost)**1.5, [v/sum(cost) for v in cost]


def root():
    # Exact separator and test-point comparisons in the sector proof.
    bound = F(17, 4)**2
    e, g2 = F(841, 1420), F(58, 71)**2/3
    emax, gmax = F(70525, 100000), F(60591, 100000)
    require(emax**3 > e**2 and gmax**3 > g2, "upper cube bounds")
    require((2*(emax+gmax))**3 < bound, "tan=2/5 trial")
    p, q, t = F(15874, 10000), F(48, 100), F(121, 100)
    require(p**3 < 4 and q**3 < F(1, 9) and t**3 < F(16, 9), "lower cube bounds")
    require(F(9, 23)*(2+p)**3 > bound, "mixed sectors, large sine")
    require((1+q+t)**3 > bound, "mixed sectors, small sine")
    require(8*F(64*3, 81) > bound, "same sector")

    def poly(x):
        return 8192*x**4 - 3*(1+x)**2*(3-12*x+x*x)**3

    lo, hi = F(16029147, 10**8), F(16029148, 10**8)
    require(poly(lo) < 0 < poly(hi), "unique interior critical point")
    print("Rational sector comparisons passed. Root between", float(lo), "and", float(hi))
    for _ in range(60):
        m = (lo+hi)/2
        if poly(m) < 0:
            lo = m
        else:
            hi = m
    return atan(sqrt(float((lo+hi)/2)))


def verify(weights, points):
    for j, target in enumerate((0, 0, 0, 0, 2)):
        close(sum(w*row(t)[j] for w, t in zip(weights, points)), target, "mode")
    c, split = budget(weights)
    close(sum(split), 1, "split")
    # Direct adversarial error sweep on the active channels for h=B=1.
    active = [(w, f) for w, f in zip(weights, split) if f > 0]
    maximum = max(abs(sum(sign*w/sqrt(f) for sign, (w, f) in zip(signs, active)))
                  for signs in product((-1, 1), repeat=len(active)))
    close(c, maximum, "corner")
    return c, split


def examine(title, points, w):
    c, split = verify(w, points)
    print(title)
    print("  angle, signed weight, share of budget")
    for t, x, f in zip(points, w, split):
        print("  %12.7f  % .10f  %.10f" % (degrees(t), x, f))
    print("  radius factor %.10f, squared %.10f" % (c, c*c))
    return c


def check():
    a = root()
    n = 0
    best = (float("inf"), None)
    angles = [radians(t) for t in range(1, 180) if t % 60]
    for u, v in combinations(angles, 2):
        w = formula(u, v)
        direct = independent(GRID+[u, v])
        for x, y in zip(w, direct):
            close(x, y, (u, v))
        c, _ = budget(w)
        if c < best[0]:
            best = c, (degrees(u), degrees(v))
        n += 1
    print(n, "one-degree pairs checked by independent elimination. Best on this mesh", best)
    test = examine("Fixed grid plus the optimal pair", GRID+[a, -a], formula(a, -a))
    require(test < best[0] and 18 < test*test < 19, "threshold for h=V=1")
    for tag, t in (("Previous symmetric example", pi/6), ("Simple trial", atan(2/5))):
        cost = examine(tag, GRID+[t, -t], formula(t, -t))
        if t == pi/6:
            close(cost**2, 64/3, "30 degrees")
            close(8*sum(abs(v) for v in formula(t, -t))**2, 128/3, "eight equal budgets")
        require(test < cost, "chosen angle")
    free = examine("Freely placed", [pi/8+j*pi/4 for j in range(4)], [(-1)**j/2 for j in range(4)])
    close(free, 4, "free")
    print("With h=V=1, budget 17 passes the free design and fails the six-plus-two design.")
    print("At 19 both can pass. Equality at the threshold cannot guarantee the sign.")


if __name__ == "__main__":
    check()
