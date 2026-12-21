import numpy as np
import itertools as it
from pathlib import Path
from collections import Counter
import columns


def tables(a, g):
    u = g[:, :3]
    w = g[:, 3:]
    row = np.arange(len(a))
    k = u.astype(bool).argmax(1)
    d = u[row, k]
    assert np.all(d > 0)
    c = a[row, :, 6 + k]
    b = a * d[:, None, None]
    b[:, :, :6] += c[:, :, None] * w[:, None, :]
    b[:, :, 6:] -= c[:, :, None] * u[:, None, :]
    Q = b[:, :, 6:].transpose(0, 2, 1)
    assert not Q[row, k].any()
    b = np.concatenate(
        [
            b[:, :, :6],
            Q[np.arange(3) != k[:, None]].reshape(len(a), 2, 9).transpose(0, 2, 1),
        ],
        axis=2,
    )
    return b, d


def filt(t, d):
    count = Counter()
    inactive = (t[:, :, 6:] == 0).all(2)
    a, b = t[:, :, :3], t[:, :, 3:6]
    A = (a * a + b * b).sum(2)
    B = ((2 * a + b) * b).sum(2)
    k = inactive.argmax(1)
    ids = np.arange(len(A))
    keep = (((A == A[ids, k, None]) & (B == B[ids, k, None])) | ~inactive).all(1)
    print("after fixed lengths", keep.sum())
    D = np.array(columns.half)
    signs = np.array(list(it.product([1, -1], repeat=8)), dtype=int)
    signs = np.column_stack((signs, np.ones(len(signs), int)))
    # D, up to reversal, mark every position with a repeated sum
    for r in np.flatnonzero(keep):
        pts = signs @ t[r]
        pts = pts[(pts[:, 6:] == 0).all(1), :6]
        u, v = pts[:, :3], pts[:, 3:6]
        ca = ((u * u + v * v).sum(1) == 12 * d[r] ** 2) & (
            ((2 * u + v) * v).sum(1) == -4 * d[r] ** 2
        )
        if ca.sum() < 6:
            keep[r] = False
            continue
        u, v = u[ca], v[ca]
        g = u @ u.T + v @ v.T
        h = u @ v.T + v @ u.T + v @ v.T
        good = (g + h == 0) & (abs(g) == 4 * d[r] ** 2)

        def clique(opts, n):
            if n == 0:
                return True
            for m, i in enumerate(opts):
                if len(opts) - m < n:
                    return False
                if clique([k for k in opts[m + 1 :] if good[i, k]], n - 1):
                    return True
            return False

        if not clique(list(range(len(g))), 6):
            keep[r] = False
            continue
        dd = 2 * d[r] * D
        counted = 0
        for x in dd:
            counted += ((pts == x).all(1) | (pts == -x).all(1)).sum()
        assert counted >= 10
        if counted > 10:
            keep[r] = False
    print("after duplicate D", keep.sum())
    return keep


def run():
    s = np.loadtxt("s6", dtype=int)[:, 1:].reshape(-1, 9, 9)
    table = np.loadtxt("k1", dtype=int)
    assert abs(table[:, 1:]).max() <= 10
    b, d = tables(s[table[:, 0]], table[:, 1:])
    print("Bounds", abs(b).sum(1).max(0))
    keep = filt(b, d)
    np.savetxt(
        "live1", np.c_[table[keep, 0], d[keep], b[keep].reshape(-1, 72)], fmt="%d"
    )
    print("Final bounds", abs(b[keep]).sum(1).max(0), Counter(d[keep]))


if __name__ == "__main__":
    run()
