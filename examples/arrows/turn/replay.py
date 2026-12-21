from frames import (
    D,
    H,
    I,
    L,
    O,
    add,
    sub,
    mul,
    sc,
    times,
    dot,
    sq,
    neg,
    cross,
    canon,
    lin,
    divide,
    orbits,
    rigid,
    labelling,
)
from assignments import eq, enumerate_cases, maskrows
from math import isqrt
from itertools import product, combinations
from collections import Counter


def sgn(x):
    a, b = x
    t = 2 * a + b
    if t >= 0 and b >= 0:
        return int(bool(t or b))
    if t <= 0 and b <= 0:
        return -1
    return (1 if t > 0 else -1) * (1 if t * t > 5 * b * b else -1)


def vec(row):
    return tuple(a for a, b in row[:3]) + tuple(b for a, b in row[:3])


def delta(rows):
    u, v = map(vec, rows)
    x, y = [r[3] for r in rows]
    return sub(mul(L, sq(cross(u, v))), sq(sub(times(x, v), times(y, u))))


def checkGL(rows, r):
    for m in rows:
        j = next(i for i, x in enumerate(m) if x != O)
        if r[j] != O:
            r = [sub(mul(m[j], a), mul(r[j], b)) for a, b in zip(r, m)]
    return all(a == O for a in r)


def signs(V, d):
    return {
        add(lin(s, V), sc(d, h) + (0,)) for s in product((0, 1), repeat=4) for h in H
    }


def ksquare(x):
    # For x=a+b*phi, twice the rational part is 2a+b.
    # If x=y^2, (Tr y)^2=Tr x+2N(y), 5 n^2=Tr x-2N(y)
    # when y=(m+n*sqrt(5))/2. N(y) is a signed square root of N(x).
    a, b = x
    M = a * a + a * b - b * b
    if M < 0 or isqrt(M) ** 2 != M:
        return False
    for q in [-isqrt(M), isqrt(M)]:
        t = 2 * a + b + 2 * q
        h = 2 * a + b - 2 * q
        if (
            t >= 0
            and h >= 0
            and not h % 5
            and isqrt(t) ** 2 == t
            and isqrt(h // 5) ** 2 == h // 5
        ):
            m, n = isqrt(t), isqrt(h // 5)
            assert m * n == abs(b)
            return True
    return False


def geometry(V, d, rows, n):
    # t is outside K^3. A linear condition holds iff its augmented
    # row is in the span of the two independent equations for t.
    pts = signs(V, d)
    R = sc(d * d, (4, -2))
    assert d % 2 == 0
    T = sc(d * d // 2, (6, -3))
    assert not any(checkGL(rows, eq(x, x, T)) for x in pts)
    rays = [
        x for x in pts if x == canon(x) and neg(x) in pts and checkGL(rows, eq(x, x, R))
    ]
    if n == 6:
        assert not rays
        return
    assert n == 5 and len(rays) == 6 and all(v[-1] == 0 for v in rays)
    pairs = [(x, y) for x, y in combinations(rays, 2) if dot(x[:6], y[:6]) == O]
    assert len(pairs) == 3 and len(set(i for a in pairs for i in a)) == 6
    # Each perpendicular pair of lines supplies two half-edge vectors.
    axes = {canon(divide(add(x, w), 2)) for x, y in pairs for w in [y, neg(y)]}
    assert len(axes) == 3
    assert all(sq(a[:6]) == sc(d * d, (2, -1)) for a in axes)
    assert all(dot(a[:6], b[:6]) == O for a, b in combinations(axes, 2))
    assert {
        canon(add(x, w)) for x, y in combinations(axes, 2) for w in [y, neg(y)]
    } == set(rays)
    cube = {lin(c, list(axes)) for c in product((1, -1), repeat=3)}
    assert cube <= {sc(d, h) + (0,) for h in H}
    # In this representative, the original cube is axis-aligned.
    assert cube == {
        sc(d, tuple(-j for j in c) + c) + (0,) for c in product((1, -1), repeat=3)
    }


def main():
    if not __debug__:
        raise RuntimeError("Do not disable assertions.")
    assert not ksquare((2, 0))
    assert all(ksquare(mul((a, b), (a, b))) for a, b in product(range(-8, 9), repeat=2))
    tables = {k: list(maskrows(k)) for k in (3, 4, 5)}
    assert [len(t) for t in tables.values()] == [15, 6, 0]
    cases = orbits(rigid())
    survivors = Counter()
    for n, S in cases:
        shifts, labels, cost = labelling(S)
        hist = dict(sorted(Counter(x.bit_count() for x in shifts.values()).items()))
        print("Orbit", n, "minimum unconstrained shifts", cost, "tips per shift", hist)
        assert cost == {1: 2, 30: 7, 10: 4, 6: 4, 5: 3}[n]
        if n == 1:
            assert set(S) == {sc(D, x) for x in I}
            print("Aligned case handled separately by try_ten.py and more_ten.py.")
            continue
        stats = Counter()
        for V, d, rows, ms, zs in enumerate_cases(labels, tables, stats):
            assert len(rows) == 2
            value = delta(rows)
            if sgn(value) < 0:
                stats["no real root"] += 1
                continue
            if ksquare(value):
                stats["inside K"] += 1
                continue
            assert sgn(value) > 0 and not ksquare(sc(2, value))
            stats["real outside K"] += 1
            # The determinant test alone suffices. Independently ask which
            # positions are at the correct radius under the true equations.
            geometry(V, d, rows, n)
            survivors[n] += 1
        print("  ", dict(stats), flush=True)
    assert survivors == {5: 96, 6: 20}
    print("96 quarter-turn descriptions with three disjoint right-angle pairs.")
    print("20 descriptions at tan(theta)=2 without any eligible antipodal pair.")
    print("None of the 116 supplies a point at the tetrahedron radius.")
    print("No square root of two in any of their coordinate fields.")


if __name__ == "__main__":
    main()
