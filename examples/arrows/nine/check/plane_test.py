import numpy as np
from itertools import product
import sys, columns
from collections import Counter


def check(file):
    data = np.loadtxt(file, dtype=int, ndmin=2)
    print("records", len(data), "max", abs(data[:, 1:]).max())
    signs = np.array(list(product([-1, 1], repeat=8)), dtype=int)
    signs = np.column_stack((signs, np.ones(len(signs), int)))
    src = np.loadtxt("s6", dtype=int)[:, 1:].reshape(-1, 9, 9)
    D = np.asarray(columns.half)
    acc = Counter()
    answer = []

    def clique(opts, n, good):
        if not n:
            return True
        for m, i in enumerate(opts):
            if len(opts) - m < n:
                return False
            if clique([k for k in opts[m + 1 :] if good[i, k]], n - 1, good):
                return True
        return False

    def classify(row):
        mid, d = row[:2]
        m = src[mid]
        x = m[:, :6] * d + m[:, 6:] @ row[2:20].reshape(3, 6)
        y = m[:, 6:] @ row[20:]
        assert abs(x).max() <= 10**6 and d <= 10**6
        pts = (signs @ x)[signs @ y == 0]
        a, b = pts[:, :3], pts[:, 3:]
        q = (a * a + b * b).sum(1)
        w = ((2 * a + b) * b).sum(1)
        C = (q == 24 * d * d) & (w == -12 * d * d)
        if C.sum() < 4:
            return "cube"
        I = (q == 12 * d * d) & (w == -4 * d * d)
        if I.sum() < 6:
            return "ico"
        cubeA, cubeB = a[C], b[C]
        f = cubeA @ cubeA.T + cubeB @ cubeB.T
        g = cubeA @ cubeB.T + cubeB @ cubeA.T + cubeB @ cubeB.T
        if not clique(list(range(len(f))), 4, (f + 2 * g == 0) & (abs(g) == 4 * d * d)):
            return "angles"
        u, v = a[I], b[I]
        f = u @ u.T + v @ v.T
        g = u @ v.T + v @ u.T + v @ v.T
        if not clique(list(range(len(f))), 6, (f + g == 0) & (abs(g) == 4 * d * d)):
            return "Iangles"
        ds = pts[(q == 12 * d * d) & (w == 0)]
        for v in 2 * d * D:
            cnt = ((ds == v).all(1) | (ds == -v).all(1)).sum()
            assert cnt
            if cnt > 1:
                return "dup"
        answer.append(row)
        return "open"

    for a in data:
        acc[classify(a)] += 1
    print(acc)
    # The fixed part is in K. A non-K vector is the remaining coordinate.
    # Every active arrow requires a specific inner product with it.
    # Test the resulting three-column system over K, with unbounded integers.
    from plane import mul, scale, diff, dot, O
    from collections import Counter as C

    errors = C()
    for row in answer:
        v = src[row[0]]
        x = (v[:, :6] * row[1] + v[:, 6:] @ row[2:20].reshape(3, 6)).tolist()
        y = (v[:, 6:] @ row[20:]).tolist()
        l = dot(x[y.index(0)], x[y.index(0)])
        mat = [
            [scale(4 * u, (g[i], g[i + 3])) for i in range(3)]
            + [diff(scale(4 - u * u, l), scale(4, dot(g, g)))]
            for g, u in zip(x, y)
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
        assert any(r[3] != O and all(u == O for u in r[:3]) for r in mat)
        errors[k] += 1
    assert len(answer) == 96
    print("Inconsistent inner products by coefficient rank", errors)


if __name__ == "__main__":
    check(sys.argv[1])
