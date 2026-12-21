from itertools import combinations_with_replacement
from frames import *
from math import lcm, isqrt
import json
from functools import lru_cache

M = [[dot(x, y)[1] + int(i == j) for i, x in enumerate(F)] for j, y in enumerate(F)]


def tr(A):
    return list(zip(*A))


def mat(A, B):
    return [lin(x, B) for x in A]


def sgn(x):
    a, b = x
    t = 2 * a + b
    if t >= 0 and b >= 0:
        return int(bool(t or b))
    if t <= 0 and b <= 0:
        return -1
    return (1 if t > 0 else -1) * (1 if t * t > 5 * b * b else -1)


def kl(x):
    return (x[0] + x[1], -x[1])


def good(a, b):
    return sgn(sub(a, b)) >= 0 and sgn(kl(sub(a, b))) >= 0


def sqr(x):
    a, b = x
    g = a * a + a * b - b * b
    if g < 0 or isqrt(g) ** 2 != g:
        return False
    for s in {isqrt(g), -isqrt(g)}:
        h, t = 2 * a + b + 2 * s, 2 * a + b - 2 * s
        if (
            h >= 0
            and t >= 0
            and not t % 5
            and isqrt(h) ** 2 == h
            and isqrt(t // 5) ** 2 == t // 5
        ):
            return True
    return False


def metric(b, ty):
    N = mat(b, tr(b))
    den = det(N)
    A = adj(N)
    assert den > 0
    C = mat(mat(A, mat(mat(b, M), tr(b))), A)
    # axis is the image of any nonzero vector in the rational kernel of b.
    for unit in product((0, 1), repeat=6):
        if sum(unit) != 1:
            continue
        z0 = sub(sc(den, unit), lin(lin(lin(unit, tr(b)), A), b))
        if any(z0):
            break
    d0 = sq(lin(z0, F))
    # L/sqrt5 = p
    G = [
        [add(sc(a * den, (3, -1)), sc(c, (-1, 1))) for a, c in zip(x, y)]
        for x, y in zip(A, C)
    ]

    def vec(x):
        return tuple((ty + 1) * v - x[4] for v in x[:4])

    @lru_cache(None)
    def ip(a, b):
        p = q = 0
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        c, d = G[i][j]
                        p += x * y * c
                        q += x * y * d
        return (p, q)

    z = (0,) * 4
    opts = list(product((0, 1), repeat=5))
    S = set(map(vec, opts))

    def norm(a):
        return ip(a, a)

    arrows = [vec(x) for x in opts if sum(x) == 1]
    lines = {}
    for x in S - {z}:
        key = frozenset(
            y for y in S if mul(ip(x, y), ip(x, y)) == mul(norm(x), norm(y))
        )
        lines[key] = 1
    Ogroups = {}
    for key in lines:
        Olines = {canon(a) for a in key if neg(a) in S}
        for trip in combinations_with_replacement(sorted(Olines), 3):
            mag = tuple(map(sum, zip(*(norm(x) for x in trip))))
            if not any(mag) or z in trip:
                continue
            # d0*(1-tau)/(2*tau) is a square, with tau = 2p²den²/mag
            H = sc(den * den, (4, -2))
            if not good(mag, H):
                continue
            if not sqr(mul(d0, mul(sub(mag, H), sc(2, H)))):
                continue
            if not all(good(mul(mag, (3, -1)), mul(norm(a), (4, -2))) for a in arrows):
                continue
            Ogroups.setdefault(mag, []).append(trip)
    if not Ogroups:
        return {}
    Tg = {}
    for key in lines:
        for trip in combinations_with_replacement(sorted(key), 3):
            last = neg(tuple(map(sum, zip(*trip))))
            if last in key and last >= trip[-1]:
                mag = tuple(map(sum, zip(*(norm(x) for x in (*trip, last)))))
                if mag in Ogroups:
                    Tg.setdefault(mag, []).append((*trip, last))
    return {mag: (Ogroups[mag], Tg[mag], den) for mag in Tg}
