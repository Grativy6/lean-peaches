"""Small exact controls for orthogonal frames and dual measurements."""

from itertools import combinations, permutations, product
from columns import half, neg, dot, diff
import options as op
import numpy as np


def check():
    # Check the D frame order used in stars.cpp (same flags as the eight-arrow control).
    lines = half + [neg(p) for p in half]
    stars = set()
    for q in combinations(range(10), 4):
        for signs in product((0, 10), repeat=3):
            Q = (q[0],) + tuple(t + z for t, z in zip(q[1:], signs))
            if not any(map(sum, zip(*(lines[i] for i in Q)))):
                stars.add(q)
    assert len(stars) == 5
    for a, b in combinations(stars, 2):
        assert len(set(a) & set(b)) == 1
    seen = set()
    for p in op.sx:
        for j, k in [(1, 2), (2, 1)]:
            seen.add(
                (
                    p[0],
                    p[j] % 10,
                    p[k] % 10,
                    p[3] % 10,
                    frozenset(p[i] % 10 for i in (4, 6, 8)),
                )
            )
    required = set()
    for first, second in permutations(stars, 2):
        (a,) = set(first) & set(second)
        for b, c, d in permutations(set(first) - {a}):
            for e in [a, a + 10]:
                required.add((e, b, c, d, frozenset(set(second) - {a})))
    assert seen == required and len(seen) == 240
    a, b, c, e, f, x = [lines[j] for j in [0, 11, 12, 14, 16, 5]]
    g = lines[18]
    assert not any(map(sum, zip(a, b, c, lines[3])))
    assert not any(map(sum, zip(a, e, f, g)))
    assert diff(x, diff(g, b)) == lines[7] and diff(x, diff(c, f)) == lines[9]
    assert len(op.piv(np.array([a, b, c, e, f, x]))) == 6
    # For oriented pairs of I, their common dot determines the orbit.
    e = np.eye(3, dtype=int)
    I = np.array(
        [
            np.r_[2 * (s * e[(i + 2) % 3] - e[(i + 1) % 3]), 2 * e[(i + 1) % 3]]
            for i in range(3)
            for s in (1, -1)
        ]
    )
    assert len(op.piv(I)) == 6
    u, v = I[:, :3], I[:, 3:]
    A = u @ u.T + v @ v.T
    B = u @ v.T + v @ u.T + v @ v.T
    assert (A.diagonal() == 12).all() and (B.diagonal() == -4).all() and B[0, 1] == -4
    assert (abs(B) == 4).all() and ((A + B) == 8 * np.eye(6)).all()
    frames = set()
    for p in permutations(range(6)):
        signs = np.array(
            [1] + [int(B[0, i] == B[p[0], p[i]]) * 2 - 1 for i in range(1, 6)]
        )
        if (signs[:, None] * signs * B[np.ix_(p, p)] == B).all():
            frames.add((p[0], p[1], signs[1]))
    assert len(frames) == 30
    print(
        "Exact frame checks: 240 D flags, 30 I pairs up to common reversal at fixed dot."
    )
    # Real trace norm of every sign functional on D.
    assert len(op.forms) == 12
    for idx in op.forms:
        val = np.rint(np.linalg.solve(op.D[op.base], op.w[idx, op.base])).astype(int)
        assert (op.D @ val == op.w[idx]).all()
        X = val[:3]
        B = 2 * val[3:] - X
        assert 5 * (X @ X) + B @ B == 10 and abs(X @ B) == 1


if __name__ == "__main__":
    check()
