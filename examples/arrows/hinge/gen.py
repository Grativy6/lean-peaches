from frames import *
from assignments import minimal
from itertools import combinations_with_replacement
from math import gcd
from collections import Counter


def ordered(r):
    for cols in combinations_with_replacement(product((0, 1), repeat=r), 5):
        m = tuple(zip(*cols))
        if min(map(sum, m)) < 2 or len(set(m)) != r:
            continue
        if any(add(x, y) in m for x, y in combinations(m, 2)):
            continue
        yield m


def extend(ms):
    r = len(ms)
    for t in combinations(range(5), 5 - r):
        W = ms + tuple(tuple(int(x == i) for x in range(5)) for i in t)
        detW = det(W)
        if detW:
            J = adj(W)
            assert all(
                lin(row, J) == sc(detW, tuple(int(i == j) for j in range(5)))
                for i, row in enumerate(W)
            )
            return J, detW


def types():
    tables = {2: [], 3: [], 4: []}
    for r in [2, 3, 4]:
        for ms in ordered(r):
            p = extend(ms[:3])
            if r == 4:
                if extend(ms):
                    continue
                assert p
            assert p
            J, d = p
            if r == 4:
                c = lin(ms[3], J)
                assert not any(c[3:])
                tables[r].append((J, d, (*c[:3], -d)))
            else:
                tables[r].append((J, d, None))
    return tables


def orbit(S):
    d = det(F)
    A = adj(F)
    for q in groups():

        def apply(v):
            return divide(lin(lin(v, A), q), d)

        if set(map(apply, S)) == set(S):
            yield q


def orbreps(S):
    Z, labels, _ = labelling(S)
    G = list(orbit(S))
    M = adj(F)
    d = det(F)
    poss = list(Z)
    idx = {x: i for i, x in enumerate(poss)}
    maps = [[] for g in G]
    for x in poss:
        y = lin(x, M)
        for f, g in zip(maps, G):
            f.append(idx[divide(lin(y, g), d)])
    used = set()
    for cover in minimal(labels):
        r = len(cover)
        for zs in product(*(labels[m] for m in cover)):
            h = tuple(sorted(idx[x] for x in zs))
            if h in used:
                continue
            used.update(tuple(sorted(m[i] for i in h)) for m in maps)
            yield zs


if __name__ == "__main__":
    tables = types()
    print(
        {k: len(v) for k, v in tables.items()},
        Counter(tuple(sorted(c)) for _, _, c in tables[4]),
    )
    for n, ca, sa in poses:
        S = turn(ca, sa)
        C = Counter()
        Z, M, cost = labelling(S)
        good = []
        for zs in orbreps(S):
            k = len(zs)
            C[k] += 1
            if k == 4:
                assert all(
                    tuple(sorted(c))
                    in {
                        (-1, -1, 1, 1),
                        (-1, -1, 1, 2),
                        (-2, -1, 1, 1),
                        (-2, 1, 1, 1),
                        (-1, -1, -1, 2),
                    }
                    for _, _, c in tables[4]
                )
                w = tuple(map(sum, zip(*zs)))
                if not (
                    any(w == sc(3, t) for t in zs)
                    or any(
                        w == sc(2, add(x, y)) or w == add(sc(3, x), sc(2, y))
                        for x, y in permutations(zs, 2)
                    )
                ):
                    continue
            good.append(zs)
        print(n, C, Counter(len(v) for v in good))
        import json

        json.dump(good, open(f"poss{n}.json", "w"))
