"""Check common tilt with rational enclosures and compare Room A's 87 positions.

Run with python3 -B tilt.py. Angles on the command line are in degrees.
The price is for a sign test in the bounded two-harmonic model.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def inv_tan(q):
    a = sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(28))
    return a, a+Q(1, 57*q**57)


# Machin's identity with alternating arctangent remainders.
a, b = inv_tan(5)
c, d = inv_tan(239)
PI = (16*a-4*d, 16*b-4*c)


def taylor(t, odd):
    s = sum((-1)**j*t**(2*j+odd)/factorial(2*j+odd) for j in range(14))
    return s, s+t**(28+odd)/factorial(28+odd)


def interval(degrees, v, w):
    if degrees == 0:
        return v, v
    if degrees >= Q(45, 2):
        return -w, -w
    if degrees == Q(45, 4) and v == w:
        return Q(0), Q(0)
    x, y = [p*degrees/45 for p in PI]
    return (v*taylor(y, 0)[0]-w*taylor(y, 1)[1],
            v*taylor(x, 0)[1]-w*taylor(x, 1)[0])


def classify(deg, v, w, h, budget):
    if min(v, h, budget) <= 0 or min(w, deg) < 0:
        raise ValueError("V, h and budget must be positive. W and the angle must be nonnegative.")
    lo, hi = interval(deg, v, w)
    require(lo <= hi, "order")
    if hi <= 0:
        return "ambiguous even with exact readings", None
    if lo <= 0:
        return "unresolved at this precision", None
    floor = (16*h*h/hi**2, 16*h*h/lo**2)
    if budget > floor[1]:
        return "guaranteed", floor
    if budget <= floor[0]:
        return "ambiguous within noise", floor
    return "unresolved at this precision", floor


def print_test(deg, v, w, h, budget):
    result, floor = classify(deg, v, w, h, budget)
    print("degrees", float(deg), "V", v, "W", w, "h", h, "budget", budget, result)
    if floor:
        lo, hi = floor
        # Round outwards for display.
        scale = 10**8
        low, high = (scale*lo)//1, -((-scale*hi)//1)
        print(f"  strict budget threshold between {low//scale}.{low%scale:08} and "
              f"{high//scale}.{high%scale:08}")
    return result


def audit_arrays():
    src = HERE.parents[1]/"a"/"bracket"
    sys.path.insert(0, str(src))
    import triad as a
    print("Room A's triad", sha256(Path(a.__file__).read_bytes()).hexdigest())
    n = 29

    def move(origin, offsets):
        return {k: [((p+offsets[k]) % 1, x) for p, x in rows] for k, rows in origin.items()}

    def comparison(example, offset, widths, expect):
        out = a.evaluate(example)
        for key in ("inner", "outer"):
            worst = widths["middle"]+widths[key]+Q(2, n)+4*abs(offset)
            require(Q(out["comparisons"][key]["worst_loss"]) == worst, (key, offset))
        require(out["status"] == expect, (offset, out))
        return Q(out["normalized_cost"])

    design = a.layout()
    cost = comparison(design, Q(0), a.SPANS, "protected")
    print("Exact layout", float(cost))
    for degrees in (Q(1, 1_000_000), Q(7), Q(151, 2)):
        rotated = move(design, {key: degrees/360 for key in design})
        require(comparison(rotated, Q(0), a.SPANS, "protected") == cost, "rotation")
    print("Common rotations by 0.000001, 7 and 75.5 degrees passed")
    for degrees, state in [(Q(1, 100_000_000), "protected"), (Q(1, 1_000_000), "can tie")]:
        shifted = move(design, {key: degrees/360 if key == "middle" else Q(0) for key in design})
        require(comparison(shifted, degrees/360, a.SPANS, state) == cost, "same cost")
        print("Middle alone shifts by", float(degrees), "degrees", state)

    error = Q(1, 7200)
    widths = {key: x-4*error for key, x in a.SPANS.items()}
    require(min(widths.values()) > 0, "positive adjusted spans")
    rebuilt = a.layout(widths=widths)
    for sign in (1, -1):
        offsets = {key: sign*(error if key=="middle" else -error) for key in widths}
        new = comparison(move(rebuilt, offsets), 2*error, widths, "protected")
    require(new < Q("63476.442"), new)
    print("Opposite 0.05 degree shifts protected at", float(new), "increase %", float(100*(new/cost-1)))
    for flank, limits in a.GAPS.items():
        nominal = a.SPANS[flank]+a.SPANS["middle"]+Q(2, n)
        print(flank, "critical differential degrees between", *(float(90*(x-nominal)) for x in limits))


def audit():
    for d, v, w, h, b, expected in [
        (0, 1, 1, 1, 16, "ambiguous within noise"),
        (0, 1, 1, 1, 17, "guaranteed"),
        (5, 1, 1, 1, 44, "ambiguous within noise"),
        (5, 1, 1, 1, 45, "guaranteed"),
        (10, 1, 1, 1, 1000, "ambiguous within noise"),
        ("11.25", 1, 1, 1, 1000000, "ambiguous even with exact readings"),
        ("22.5", 1, 0, 1, 1000000, "ambiguous even with exact readings"),
        ("2", 2, 0, 1, 5, "guaranteed")]:
        require(print_test(*map(Q, (d, v, w, h, b))) == expected, d)
    audit_arrays()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true")
    cli.add_argument("--degrees", type=Q, default=Q(5))
    cli.add_argument("--V", type=Q, default=Q(1))
    cli.add_argument("--W", type=Q, default=Q(1))
    cli.add_argument("--h", type=Q, default=Q(1))
    cli.add_argument("--budget", type=Q, default=Q(45))
    args = cli.parse_args()
    if args.check:
        audit()
    else:
        print_test(args.degrees, args.V, args.W, args.h, args.budget)
