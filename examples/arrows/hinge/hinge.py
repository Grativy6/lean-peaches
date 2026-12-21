"""All spin angles for the 11-arrow family. Python standard library only.
Closed intervals use integer multiples of 10^-40. Decisions are strict.
Coordinates are relative to half the sum of the first six arrows.
"""

from math import isqrt
from itertools import product, combinations
from collections import Counter
import json
from pathlib import Path

S = 10**40


def I(x):
    return x if isinstance(x, Bound) else Bound(x * S, x * S)


class Bound:
    __slots__ = "lo", "hi"

    def __init__(self, a, b):
        assert type(a) == int and type(b) == int and a <= b
        self.lo = a
        self.hi = b

    def __neg__(self):
        return Bound(-self.hi, -self.lo)

    def __add__(self, b):
        b = I(b)
        return Bound(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-I(b))

    def __rsub__(self, b):
        return I(b) + (-self)

    def __mul__(self, b):
        b = I(b)
        a = (self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi)
        return Bound(min(a) // S, -(-max(a) // S))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = I(b)
        assert b.lo > 0
        return self * Bound((S * S) // b.hi, -((-S * S) // b.lo))

    def root(self):
        assert self.lo > 0
        return Bound(isqrt(self.lo * S), 1 + isqrt(self.hi * S))

    def sign(self):
        if self.lo > 0:
            return 1
        if self.hi < 0:
            return -1
        raise ArithmeticError("A decision interval touched zero")

    def mid(self):
        return (self.lo + self.hi) / (2 * S)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def mag(a):
    return dot(a, a)


def add(*args):
    return tuple(sum(h) for h in zip(*args, strict=True))


def scale(k, a):
    return tuple(k * t for t in a)


def sub(a, b):
    return add(a, scale(-1, b))


def vec(*a):
    return tuple(map(I, a))


p = (I(5).root() - 1) / 2
L = 1 + p * p
q = (I(2).root() * p - L) / 3
x = 3 * (1 + q) / 8
y = 3 * (q - 1) / 4
r = ((L - 2 * x * x - y * y) / 2).root()
h = vec(1, 1, -1)
Z = vec(q, q, q)
a = vec(x + r, x - r, y)
b = sub(h, a)
c = sub(Z, a)
W = scale(-1, add(a, b, c))
center = vec(0, 1 + p, 1)
W2 = mag(W)
R = L - W2 / 4
T = 3 * p * p / 2
F = [
    vec(0, 1, -p),
    vec(0, 1, p),
    vec(-p, 0, 1),
    vec(p, 0, 1),
    vec(-1, p, 0),
    vec(1, p, 0),
]
fixed = F + [a, b, c]


def sums(A):
    ans = [vec(0, 0, 0)]
    for v in A:
        ans = ans + [add(u, v) for u in ans]
    return ans


# Integer pairs a+b*p, so witnesses for H and all translated vertices
# are found by exact vector addition, without evaluating any square roots.
def group_proof():
    A = [
        (0, 1, 0, 0, 0, -1),
        (0, 1, 0, 0, 0, 1),
        (0, 0, 1, -1, 0, 0),
        (0, 0, 1, 1, 0, 0),
        (-1, 0, 0, 0, 1, 0),
        (1, 0, 0, 0, 1, 0),
    ]
    H = [(0, -1, -1, 0, -1, 0)]
    for v in A:
        H = H + [add(u, v) for u in H]
    assert len(set(H)) == 64
    s = (1, -1)

    def rot(v):
        return [v, v[1:3] + v[:1] + v[4:6] + v[3:4], v[2:3] + v[:2] + v[5:6] + v[3:5]]

    dode = [v + (0, 0, 0) for v in product(s, repeat=3)]
    dode += [v for i, j in product(s, repeat=2) for v in rot((0, 0, j, 0, i, j))]
    cube = [(0, 0, 0) + v for v in product(s, repeat=3)]
    h = (1, 1, -1, 0, 0, 0)
    ico = A + list(map(lambda v: scale(-1, v), A))
    table = {
        "Cube": [H.index(v) for v in cube],
        "Dodecahedron": [H.index(v) for v in dode],
    }
    table["Icosahedron"] = [
        next(
            H.index(sub(v, scale(i, h))) + bits
            for i, bits in [(1, 192), (-1, 1792)]
            if sub(v, scale(i, h)) in H
        )
        for v in ico
    ]
    tri = rot((0, 1, 1, 0, -1, 0))
    table["Octahedron"] = [
        H.index(scale(i, v)) + bits for i, bits in ((1, 320), (-1, 1664)) for v in tri
    ]
    assert all(0 < m < 2048 for ids in table.values() for m in ids)
    assert len(set(sum(table.values(), []))) == 46
    assert Counter(m >> 6 for m in table["Icosahedron"]) == {3: 6, 28: 6}
    assert Counter(m >> 6 for m in table["Octahedron"]) == {5: 3, 26: 3}
    assert all(m < 64 for m in table["Cube"] + table["Dodecahedron"])
    assert all(
        x + y == 2047 for x, y in zip(table["Octahedron"][:3], table["Octahedron"][3:])
    )
    # Check the selected masks directly against their relative target positions.
    frozen = sums(fixed)
    for name, target in (
        ("Cube", cube),
        ("Dodecahedron", dode),
        ("Icosahedron", ico),
        ("Octahedron", tri + [scale(-1, v) for v in tri]),
    ):
        for j, (mask_id, point) in enumerate(zip(table[name], target, strict=True)):
            moving = mask_id >> 9
            assert moving in (0, 3)
            pos = sub(frozen[mask_id & 511], center)
            if moving:
                pos = add(pos, W)
            expect = tuple(I(v) + p * b for v, b in zip(point[:3], point[3:]))
            if name == "Octahedron":
                expect = add(expect, scale(1 if j < 3 else -1, Z))
            for gap in sub(pos, expect):
                assert gap.lo <= 0 <= gap.hi and gap.hi - gap.lo < 10**9
    for name, ids in table.items():
        print(name, len(ids), ids)
    return table


def swing():
    assert R.sign() == 1 and W2.sign() == 1
    pts = [sub(t, center) for t in sums(fixed)]
    # Neither or both moving arrows. There are 1024 fixed masks.
    d = [(mag(add(z, w)) - T) for z in pts for w in (vec(0, 0, 0), W)]
    assert all(g.sign() for g in d)
    # Exactly the first moving arrow. Complements handle the other one.
    # For each i, |K_i+t|^2=T is 2 t.P_i + g_i=0 in the turn plane.
    K = [add(t, scale(I(1) / 2, W)) for t in pts]
    g = [mag(v) + R - T for v in K]
    P = [sub(u, scale(dot(u, W) / W2, W)) for u in K]
    gap = [4 * R * mag(v) - b * b for v, b in zip(P, g)]
    allowed = [i for i in range(512) if gap[i].sign() == 1]
    assert len(allowed) == 166
    sep = []
    for i, j in combinations(allowed, 2):
        a, b = P[i], P[j]
        det = mag(a) * mag(b) - dot(a, b) * dot(a, b)
        err = 4 * R * det - mag(sub(scale(g[i], b), scale(g[j], a)))
        sep.append(err * err.sign())
    assert len(sep) == 13695
    assert min(z.lo for z in sep) > 3 * S // 1000000
    print("Fixed masks off the T sphere", len(d))
    print("First moving arrow, masks meeting sphere", len(allowed), "out of 512")
    print(
        "Mutually incompatible pairs",
        len(sep),
        "minimum absolute residual greater than 0.000003",
    )
    print("Distinct phases on [0, 2pi)", 2 * len(allowed))
    print("Maximum simultaneous hits", 2, "opposite, hence only one usable T vertex")
    return allowed


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    group_proof()
    swing()
