from frames import (
    D,
    O,
    L,
    add,
    sub,
    mul,
    dot,
    neg,
    sc,
    lin,
    det,
    adj,
    full,
    labelling,
)
from itertools import combinations, permutations, product
from collections import Counter


def maskrows(k):
    masks = [m for m in product((0, 1), repeat=4) if sum(m) >= 2]

    def key(ms):
        return min(
            tuple(sorted(tuple(m[i] for i in perm) for m in ms))
            for perm in permutations(range(4))
        )

    seen = set()
    for ms in combinations(masks, k):
        if any(add(x, y) in ms for x, y in combinations(ms, 2)):
            continue
        if k == 4 and det(ms):
            continue
        if k == 5:
            assert any(det(v) for v in combinations(ms, 4))
            continue
        tag = key(ms)
        if tag in seen:
            continue
        seen.add(tag)
        for j in range(4):
            R = ms[:3] + (tuple(int(i == j) for i in range(4)),)
            d = det(R)
            if d:
                break
        assert d
        A = adj(R)
        assert [lin(row, A) for row in R] == [
            tuple(int(i == j) * d for j in range(4)) for i in range(4)
        ]
        if k == 4:
            coeff = (*lin(ms[3], A)[:3], -d)
            assert tuple(sorted(coeff)) in (
                (-1, -1, -1, 2),
                (-2, 1, 1, 1),
                (-2, -1, 1, 1),
                (-1, -1, 1, 1),
            )
        yield ms, A, d


def minimal(labels):
    order = sorted(labels, key=lambda m: -m.bit_count())

    def union(b):
        m = 0
        for x in b:
            m |= x
        return m

    def go(m, k, a, b):
        if m == full:
            if all(union(b[:i] + b[i + 1 :]) != full for i in range(len(b))):
                yield b
            return
        if k == 0:
            return
        for j in range(a, len(order)):
            u = order[j]
            if u.bit_count() * k + m.bit_count() < 12:
                break
            if u & ~m:
                yield from go(m | u, k - 1, j + 1, b + (u,))

    yield from go(0, 4, 0, ())


def elim(rows):
    w = list(rows)
    k = 0
    for col in range(3):
        for j in range(k, len(w)):
            if w[j][col] != O:
                break
        else:
            continue
        w[j], w[k] = w[k], w[j]
        for j in range(k + 1, len(w)):
            if w[j][col] != O:
                w[j] = [
                    sub(mul(w[k][col], a), mul(w[j][col], b))
                    for a, b in zip(w[j], w[k])
                ]
        k += 1
    if any(r[3] != O for r in w[k:]):
        return None
    return w[:k]


def eq(x, y, r):
    u, v = x[6], y[6]
    n = add(sc(v, x[:6]), sc(u, y[:6]))
    return list(zip(n[:3], n[3:])) + [sub(sub(r, dot(x[:6], y[:6])), sc(u * v, L))]


def results(V, d):
    return elim([eq(n, n, sc(d * d, L)) for n in V])


def enumerate_cases(labels, tables, counts):
    seen = set()
    for cover in minimal(labels):
        r = len(cover)
        assert r in (3, 4)
        for v in product(*(labels[t] for t in cover)):
            counts["covers " + str(r)] += 1

            for ms, A, q in tables[r]:
                if r == 4:
                    a, b, c, _ = lin(ms[3], A)
                for zs in permutations(v):
                    if r == 4 and any(
                        a * x + b * y + c * z != q * w for x, y, z, w in zip(*zs)
                    ):
                        continue
                    V = tuple(lin(row[:3], zs[:3]) + (D * row[3],) for row in A)
                    if r == 4:
                        assert lin(ms[3], V) == sc(q, zs[3]) + (0,)
                    d = D * q
                    counts["mask " + str(r)] += 1
                    if d < 0:
                        d = -d
                        V = tuple(map(neg, V))
                    key = (tuple(sorted(V)), d)
                    if key in seen:
                        continue
                    seen.add(key)
                    mat = results(V, d)
                    if mat is None:
                        counts["length failure"] += 1
                        continue
                    k = len(mat)
                    counts["rank " + str(k)] += 1
                    if k < 3:
                        yield V, d, mat, ms, zs
