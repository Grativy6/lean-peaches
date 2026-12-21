import numpy as np, itertools as it
import options as o
from collections import Counter
from math import comb
from fractions import Fraction
import sys

SIG = np.array(list(it.product([1, -1], repeat=8)))


def already_I(r, d):
    # Exact all-full subconfiguration. Its twelve fixed coordinates are an icosahedron.
    pts = set(tuple(y) for y in SIG @ r)
    e = np.eye(3, dtype=int)
    want = [
        tuple(d * np.r_[a * e[i] - b * e[(i + 1) % 3], b * e[(i + 1) % 3], 0, 0])
        for i in range(3)
        for a, b in it.product((1, -1), repeat=2)
    ]
    return all(t in pts for t in want)


def alltables(l):
    ind = np.array([[o.forms.index(j[k]) for k in o.forms] for j in o.syms])
    seen = set()
    for ix in it.combinations_with_replacement(range(12), l):
        if ix in seen or len(set(ix)) < 6:
            continue
        seen.update(tuple(x) for x in np.sort(ind[:, ix], axis=1))
        S = o.w[[o.forms[i] for i in ix]]
        if len(o.piv(S)) != 6:
            continue
        yield 0, S
    for r, a, s in o.colors():
        if r != 6:
            continue
        for j in range(3, l):
            for sparse in it.combinations_with_replacement(range(12, 12 + s), j):
                if len(set(sparse)) + (l - j) < 6:
                    continue
                for full in it.combinations_with_replacement(range(12), l - j):
                    ix = full + sparse
                    if len(set(ix)) < 6:
                        continue
                    S = a[list(ix)]
                    if len(o.piv(S)) == 6:
                        yield 2**l - 2 ** (l - j), S


def tables(l):
    for omit, A in alltables(l):
        p = o.piv(A.T)
        order = p + [i for i in range(l) if i not in p]
        B = A[order].T
        X = np.linalg.solve(B[o.base, :6], np.c_[o.D[o.base], -B[o.base, 6:]])
        Y = np.vstack((X, np.eye(l)[6:]))
        for den in range(1, 81):
            if np.max(abs(den * Y - np.rint(den * Y))) < 1e-8:
                break
        U = np.rint(den * Y).astype(int)
        assert (
            den <= 80
            and abs(U).max() <= 200
            and np.array_equal(B @ U, np.c_[den * o.D, np.zeros((10, l - 6), int)])
        )
        assert np.array_equal(U[6:], den * np.eye(l, dtype=int)[6:])
        U = U[np.argsort(order)]
        fixed = U[(U[:, 6:] == 0).all(1)]
        if len(fixed) > 1:
            x, y = fixed[:, :3], fixed[:, 3:6]
            I = (x * x + y * y).sum(1)
            J = ((2 * x + y) * y).sum(1)
            if any(I != I[0]) or any(J != J[0]):
                continue
        yield omit, den, U


def main(l):
    stat = Counter()
    bounds = np.zeros(l, int)
    with open("sp6-" + str(l), "w") as stream:
        for j, (mask, den, T) in enumerate(tables(l)):
            print(
                mask, den, int(not mask and already_I(T, den)), *T.ravel(), file=stream
            )
            stat[(mask.bit_count(), den)] += 1
            bounds = np.maximum(bounds, abs(T).sum(0))
    print(l, stat, bounds)


if __name__ == "__main__":
    main(8)
