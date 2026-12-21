import numpy as np
import options as o
from itertools import combinations
from collections import Counter


def check(inp, traces, show=True):
    tables = {}
    for l in open(inp):
        r = np.fromstring(l, sep=" ", dtype=np.int64)
        n = r[1]
        M = r[2:65].reshape(9, 7)
        P = r[65 : 65 + n * 7].reshape(n, 7)
        tables[r[0]] = M, P

    def clique(m, t):
        return any(
            all(m[x, y] for x, y in combinations(j, 2))
            for j in combinations(range(len(m)), t)
        )

    def test(row):
        m, P = tables[row[0]]
        A = np.vstack((P, -P))
        A = A[[j // 2 + len(P) * (j % 2) for j in row[1:]]]
        Y = o.D[[0, 1, 2, 4, 6, 5]] * np.array([1, -1, -1, -1, -1, 1])[:, None]
        i = next(i for i in range(9) if len(o.piv(np.vstack((A, m[i])))) == 7)
        mat = np.vstack((A, m[i]))
        den = abs(round(np.linalg.det(mat)))
        inv = np.rint(np.linalg.inv(mat) * den).astype(np.int64)
        assert (
            den > 0
            and den < 100000
            and abs(inv).max() < 100000
            and (mat @ inv == den * np.eye(7, dtype=int)).all()
        )
        w = inv @ np.block(
            [[Y, np.zeros((6, 1), int)], [np.zeros((1, 6), int), np.ones((1, 1), int)]]
        )
        assert abs(w).max() < 10**6
        g = np.gcd.reduce(np.r_[den, w.ravel()])
        den //= g
        w //= g
        V = m @ w
        Q = P @ w
        # Independent columns need at least two nonzero heights on inactive arrows.
        # Inactive columns carry *all* rational images under the normal projection.
        # If there were only two, no rational kernel vector could use either.
        off = V[:, 6] == 0
        for i, j, k in combinations(range(9), 3):
            for a, b, c in [(i, j, k), (k, i, j), (j, k, i)]:
                if any(
                    np.array_equal(2 * V[a], s * V[b] + t * V[c])
                    for s in (1, -1)
                    for t in (1, -1)
                ):
                    # W and the last non-K vector are independent over Q.
                    assert not np.array_equal(V[b], V[c])
                    assert not np.array_equal(V[b], -V[c])
                    return "midpoint", row[0]
        if off.sum() == 2:
            assert len(o.piv(np.delete(m, np.where(off)[0], axis=0))) > 5
            return "inactive", row[0]

        def mag(x):
            a, b = x[:, :3], x[:, 3:6]
            return np.c_[(a * a + b * b).sum(1), ((2 * a + b) * b).sum(1)]

        b = Q[Q[:, 6] == 0, :6]
        for name, goal, prod, k in [
            ("C", [6, -3], [2, -1], 4),
            ("I", [3, -1], [-1, 1], 6),
        ]:
            C = b[(mag(b) == np.array(goal) * den**2).all(1)]
            a, v = C[:, :3], C[:, 3:]
            AA = a @ a.T + v @ v.T
            BB = a @ v.T + v @ a.T + v @ v.T
            adj = ((AA == den**2 * prod[0]) & (BB == den**2 * prod[1])) | (
                (AA == -(den**2) * prod[0]) & (BB == -(den**2) * prod[1])
            )
            if not clique(adj, k):
                # Match the five exact unoriented lines sent to Lean.
                rays = np.asarray(
                    [
                        [1, 0, -2, 0, 0, 1],
                        [1, 1, 1, -1, -1, -1],
                        [1, -1, -1, -1, 1, 1],
                        [1, 0, 2, 0, 0, -1],
                        [0, 2, 1, 0, -1, 0],
                    ]
                )
                canon = lambda x: min(tuple(x), tuple(-x))
                assert name == "C" and len(C) == 5
                assert {canon(x) for x in C} == {canon(den * x) for x in rays}
                return name, row[0], len(C), tuple(map(int, adj.sum(0)))
        if show:
            print("residual", row, den, V.tolist())
        return "open", row[0]

    out = Counter(test(list(map(int, l.split()))) for l in open(traces))
    print("Last exact tests", out)
    return out


if __name__ == "__main__":
    assert not any(k[0] == "open" for k in check("symfull", "traceall"))
