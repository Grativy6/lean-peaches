"""Classify shifts in a fixed icosahedral frame and test the last octahedra."""

import numpy as np
import itertools as it


def prepare(path):
    # Each usable shift is a non-singleton mask on four new arrows.
    # No three add to one another, since their six coordinates are half-odd.
    masks = [x for x in it.product([0, 1], repeat=4) if sum(x) > 1]

    def rank(a):
        from options import piv

        return len(piv(a))

    def canonical(A):
        return min(
            tuple(tuple(row[i] for i in p) for row in A)
            for p in it.permutations(range(4))
        )

    for s in it.combinations(masks, 5):
        a = np.array(s)
        assert rank(a) == 4 or any(
            (a[i] + a[j] == a[k]).all() for i, j, k in it.permutations(range(5), 3)
        )
    for s in it.combinations(masks, 3):
        a = np.array(s)
        assert rank(a) >= 3 or any(
            (a[i] + a[j] == a[k]).all() for i, j, k in it.permutations(range(3))
        )
    # Symmetry of the six icosahedral lines is checked in try_ten.checks.
    e = np.eye(3, dtype=int)
    S = np.array(
        [
            np.r_[e[(i + 1) % 3] - s * e[(i + 2) % 3], s * e[(i + 2) % 3]]
            for i in range(3)
            for s in (-1, 1)
        ]
    )
    from columns import dot

    signs = list(it.product((1, -1), repeat=6))
    chosen = {}
    for sig in signs:
        v = np.array(sig) @ S
        chosen.setdefault(tuple(dot(v, v)), sig)
    assert len(chosen) == 4 and rank(S) == 6
    for i in range(6):
        for sig in signs:
            v = np.array(sig) @ S + 2 * sig[i] * S[i]
            assert tuple(dot(v, v)) != (12, -4)
    configs = set()
    for r in it.permutations(masks, 3):
        p = canonical(r)
        if p in configs:
            continue
        a = np.array(p)
        if rank(a) != 3:
            continue
        configs.add(p)
    with open(path, "w") as f:
        print(*S.ravel(), file=f)
        for x in chosen.values():
            print(*x, file=f)
        print(len(configs), file=f)
        for p in sorted(configs):
            A = np.array(p)
            for k in range(4):
                R = np.vstack((A, np.eye(4, dtype=int)[k]))
                d = round(abs(np.linalg.det(R)))
                if d:
                    break
            B = np.rint(d * np.linalg.inv(R)).astype(int)
            assert (
                d in (1, 2, 3)
                and abs(B).max() <= 6
                and (R @ B == d * np.eye(4, dtype=int)).all()
            )
            print(d, *B.ravel(), file=f)
    print(len(configs), "ordered mask triples after permutation")


def testO(cols, d, mat, frame):
    from columns import dot
    from plane import mul, diff, scale, O

    base = list(it.product((1, -1), repeat=6))
    p = [[0, 1, -z, 0, 0, z] for z in (-1, 1)]
    F = [t[i:3] + t[:i] + t[3 + i :] + t[3 : 3 + i] for i in [0, 2, 1] for t in p]
    labels = set()
    for mask in it.product((0, 1), repeat=4):
        y = [sum(k * j for k, j in zip(mask, a)) for a in zip(*cols)]
        for s in base:
            labels.add(
                tuple(
                    v + d * sum(k * j for k, j in zip(s, f))
                    for v, f in zip(y, [*zip(*F), (0,) * 6])
                )
            )

    def impose(x, y, h):
        a, b = x[-1], y[-1]
        row = [(a * y[i] + b * x[i], a * y[i + 3] + b * x[i + 3]) for i in range(3)]
        row.append(diff(diff(h, scale(a * b, (3, -1))), dot(x[:6], y[:6])))
        for r in mat[:2]:
            col = next(j for j in range(3) if r[j] != O)
            row = [diff(mul(r[col], u), mul(row[col], v)) for u, v in zip(row, r)]
        return all(e == O for e in row)

    rays = [
        x
        for x in labels
        if x > (0,) * 7
        and tuple(-j for j in x) in labels
        and impose(x, x, (16 * d * d, -8 * d * d))
    ]
    assert {tuple(x) for x in F} == set(frame)
    if len(rays) < 3:
        return "radii"
    if any(
        all(impose(u, v, O) for u, v in it.combinations(triple, 2))
        for triple in it.combinations(rays, 3)
    ):
        return "open"
    return "angles"


from plane import mul, scale, diff, dot, O
from collections import Counter


def check(name, inp):
    with open(inp) as f:
        line = list(map(int, next(f).split()))
        frame = [tuple(line[i : i + 6]) for i in range(0, 36, 6)]
    stats = Counter()

    def test(record):
        d = record[0]
        cols = [record[j : j + 7] for j in range(1, 29, 7)]
        mat = [
            [scale(2 * u, (g[i], g[i + 3])) for i in range(3)]
            + [diff(scale(4 * d * d - u * u, (3, -1)), dot(g, g))]
            for *g, u in cols
        ]
        k = 0
        for col in range(3):
            for j in range(k, len(mat)):
                if mat[j][col] != O:
                    break
            else:
                continue
            mat[j], mat[k] = mat[k], mat[j]
            for j in range(k + 1, len(mat)):
                mat[j] = [
                    diff(mul(mat[k][col], a), mul(mat[j][col], b))
                    for a, b in zip(mat[j], mat[k])
                ]
            k += 1
        if any(r[3] != O and all(u == O for u in r[:3]) for r in mat):
            return "inconsistent"
        if k == 3:
            return "full"
        assert k == 2
        return testO(cols, d, mat, frame)

    for s in open(name):
        key = test(list(map(int, s.split())))
        stats[key] += 1
    print("Exact, no opposite pair needed in this pass", stats)
    assert stats == Counter(full=24816, inconsistent=9752, radii=88)
