import numpy as np, itertools as it
from collections import Counter
from math import gcd


def basis(M):
    # recover kernel from two deleted pivots in the canonical quotient
    for d in [1, -1, 2, -2, 3, -3, 4, -4]:
        ids = [np.where((M == r).all(1))[0] for r in np.eye(7, dtype=int) * d]
        if all(len(k) for k in ids):
            break
    rem = [k[0] for k in ids]
    q = [j for j in range(9) if j not in rem]
    assert d != 0 and (M[rem] == d * np.eye(7)).all()
    B = np.zeros((2, 9), dtype=int)
    B[:, q] = np.eye(2, dtype=int) * d
    B[:, rem] = -M[q]
    assert not (B @ M).any()
    return d, rem, B


def perms(M, P):
    d, rem, B = basis(M)
    # retain only generators verified on quotient and allowed rays
    valid = {}
    orig = np.arange(len(P)) * 2
    Q = {tuple(y): 2 * i + k for i, x in enumerate(P) for k, y in enumerate((x, -x))}
    for i, j in it.combinations(range(9), 2):
        for s in (1, -1):
            if not (B[:, i] == s * B[:, j]).all():
                continue
            new = M.copy()
            new[[i, j]] = s * M[[j, i]]
            if (B @ new).any():
                continue
            trans = new[rem]
            assert np.array_equal(M @ trans, d * new)
            A = P @ trans
            if (A % d).any():
                continue
            vals = [Q.get(tuple(v), -1) for v in A // d]
            if min(vals) >= 0:
                assert sorted(k // 2 for k in vals) == list(range(len(P)))
                valid[tuple(vals)] = 1
    yield from sorted(valid)


import options as o


def write(src, dest):
    # Each discarded input has either a rational rank obstruction or
    # an exact integer functional with identical nonzero absolute values.
    stats = Counter()
    S = np.array(list(it.product([1, -1], repeat=7)), int).T
    with open(dest, "w") as out:
        for l in open(src):
            row = np.fromstring(l, sep=" ", dtype=int)
            j, n = row[:2]
            M = row[2:65].reshape(9, 7)
            V = row[65:].reshape(n, 7)
            if np.linalg.matrix_rank(V) < 7:
                assert len(o.piv(V.T)) < 7
                stats["rank"] += 1
                continue
            if np.any((np.abs(V) == abs(V[0])).all(0) & (V[0] != 0)):
                stats["direct"] += 1
                continue
            idx = o.piv(V.T)
            assert len(idx) == 7
            y = V[idx]
            den = round(np.linalg.det(y))
            assert 0 < abs(den) < 10**10
            vals = np.rint(den * np.linalg.solve(y, S)).astype(int)
            assert np.max(abs(vals)) < 10**11
            if ((abs(V @ vals) == abs(den)).all(0)).any():
                stats["dual"] += 1
                continue
            perm = list(perms(M, V))
            stats["test"] += 1
            print(*row, len(perm), *(x for v in perm for x in v), file=out)
    print("quotient filters", dict(stats))


if __name__ == "__main__":
    write("fiber9", "symfull")
