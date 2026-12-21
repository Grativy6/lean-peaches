import itertools as it
import numpy as np
import options as o
from math import comb


def gen():
    # Distinct residual columns for seven independent rows
    for ind, _ in o.R7:
        yield o.w[ind], 0
    for ix in o.colororbs():
        arr = np.zeros((2 ** (len(ix) - 1), 10), int)
        arr[:, ix] = np.array(
            [(1,) + x for x in it.product((1, -1), repeat=len(ix) - 1)]
        )
        extra = {}
        for i, r in enumerate(arr):
            extra.setdefault(o.norm(o.W[o.left] @ r), []).append(i)
        aff = extra.pop((0, 0, 0, 0), [])
        for line in set(extra) | set(o.groups):
            active = extra.get(line, [])
            sparse = aff + active
            full = o.forms + o.groups.get(line, [])
            if not sparse or (not aff and len(active) == 1 and line not in o.groups):
                continue
            a = np.vstack((o.w[full], arr[sparse]))
            yield a, len(sparse)


def main():
    count = 0
    n = 0
    s = 0
    with open("sparse7.in", "w") as f:
        for j, (a, r) in enumerate(gen()):
            p = o.piv(a)
            assert len(p) == 7 and len(a) < 64
            print(j, len(a), r, *a[:, p].ravel(), *o.D[p].ravel(), file=f)
            count += comb(len(a), 7) - (comb(len(a) - r, 7) if r else 0)
            n = max(n, len(a))
            s += 1
    print(s, n, count)


if __name__ == "__main__":
    main()
