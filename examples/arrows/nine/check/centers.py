# Off-center representations with two independent differences of midpoints.
# Integer arithmetic throughout. Signs and indices are canonicalized only
# under reversals, permutations and a change of the three chosen witnesses.
import json, sys
from pathlib import Path
import itertools as it, math
from collections import Counter, defaultdict
from itertools import product, combinations


def sign(x):
    return x if next((a for a in x if a), 1) > 0 else tuple(-z for z in x)


def rtypes(n):
    return sorted(
        set(sign(x) for x in product((-1, 0, 1), repeat=n) if abs(sum(x)) != n)
    )


def extend(es):
    a, b, c = es
    t = [(j - i, k - i) for i, j, k in zip(a, b, c)]
    for x, y in combinations(range(9), 2):
        (l, m), (r, s) = t[x], t[y]
        d = l * s - m * r
        if d:
            break
    else:
        return None
    out = []
    for f, g in product((-1, 0, 1), repeat=2):
        u = (f - a[x]) * s - (g - a[y]) * m
        v = l * (g - a[y]) - r * (f - a[x])
        if all(i * d + j * u + k * v in (-d, 0, d) for i, (j, k) in zip(a, t)):
            out.append(tuple((i * d + j * u + k * v) // d for i, (j, k) in zip(a, t)))
    return out


def size(E):
    return sum(1 << (e.count(0) - 1) for e in E if e.count(0))


def typegen():
    T = rtypes(3)
    for ix in it.combinations_with_replacement(range(len(T)), 9):
        labels = tuple(T[j] for j in ix)
        E0 = list(zip(*labels))
        if (
            min(
                tuple(sorted(sign(tuple(v[i] for i in p)) for v in labels))
                for p in [(0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
            )
            < labels
        ):
            continue
        # prune null directions with impossible equal norms
        if any(
            sum((x - y) != 0 for x, y in zip(a, b)) <= 1
            or 2 * max(abs(x - y) for x, y in zip(a, b))
            > sum(abs(x - y) for x, y in zip(a, b))
            for a, b in combinations(E0, 2)
        ):
            continue
        E = extend(E0)
        if not E or any(not any(e) for e in E) or size(E) < 23:
            continue
        if any(
            2 * max(abs(x - y) for x, y in zip(a, b))
            > sum(abs(x - y) for x, y in zip(a, b))
            for a, b in combinations(E, 2)
        ):
            continue
        yield E0, E


import numpy as np


def prune(E):
    r = tuple(a - b for a, b in zip(E[0], E[1]))
    s = tuple(a - b for a, b in zip(E[0], E[2]))
    rr = [(x, y) for x, y in set(zip(r, s)) if x or y]
    for x, y in rr:
        u = [abs(a * y - b * x) for a, b in zip(r, s)]
        if max(u) * 2 > sum(u):
            return

    i, j = next(
        (i, j) for i, j in combinations(range(9), 2) if r[i] * s[j] != s[i] * r[j]
    )
    d = r[i] * s[j] - s[i] * r[j]
    # quotient each of the 9 arrows
    M = np.delete(d * np.eye(9, dtype=int), [i, j], axis=1)
    M[i] = [(s[k] * r[j] - r[k] * s[j]) for k in range(9) if k not in (i, j)]
    M[j] = [(s[i] * r[k] - r[i] * s[k]) for k in range(9) if k not in (i, j)]
    assert not np.any(r @ M) and not np.any(s @ M)
    P = np.unique(
        np.vstack(
            [
                sig(e.count(0)) @ M[[i for i in range(9) if not e[i]]]
                for e in E
                if e.count(0) > 0
            ]
        ),
        axis=0,
    )
    if len(P) < 46:
        return
    if (P == 0).all(1).any():
        P = P[(P != 0).any(1)]
    assert np.array_equal(P, -P[::-1])
    P = P[: len(P) // 2]
    if len(P) < 23:
        return
    assert abs(P).max() <= 12 and abs(M).max() <= 4
    return M, P


from functools import lru_cache


@lru_cache(None)
def sig(n):
    return np.array(list(product((1, -1), repeat=n)))


def canon(E0, E):
    L = tuple(zip(*E0))
    key = tuple(sorted(sign(x) for x in L))
    for a, b, c in it.permutations(E, 3):
        u = tuple(x - y for x, y in zip(a, b))
        v = tuple(x - y for x, y in zip(a, c))
        if any(u[i] * v[j] != u[j] * v[i] for i, j in combinations(range(9), 2)):
            test = tuple(sorted(sign(x) for x in zip(a, b, c)))
            if test < key:
                return None
    return 1


def allE():
    for E0, E in typegen():
        if size(E) < 23:
            continue
        E = list(E0) + [a for a in E if a not in E0]
        t = prune(E)
        if t is None:
            continue
        if len(E) > 3 and not canon(E0, E):
            continue
        yield E, *t


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    n = 0
    with open(sys.argv[1], "w") as f:
        for e, m, p in allE():
            assert n < 19000 and len(p) <= 256
            print(n, len(p), *m.ravel(), *p.ravel(), file=f)
            n += 1
    assert n == 18826
    print("Two-dimensional fiber types with enough directions:", n)
