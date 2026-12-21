import options as o
import numpy as np, itertools as it
from collections import Counter


def gen():
    ind = np.array([[list(o.forms).index(j[k]) for k in o.forms] for j in o.syms])
    seen = set()
    for ix in it.combinations_with_replacement(range(12), 8):
        if ix in seen or len(set(ix)) < 6:
            continue
        seen.update(tuple(x) for x in np.sort(ind[:, ix], axis=1))
        S = o.w[[o.forms[i] for i in ix]]
        if len(o.piv(S)) != 6:
            continue
        for i in set(ix):
            j = ix.index(i)
            yield S[[j] + [k for k in range(8) if k != j]]


def param8(S):
    v = o.piv(S.T)
    assert len(v) == 6 and v[0] == 0
    M = S[v + [k for k in range(8) if k not in v]].T
    piv = o.piv(M.T[:6])
    assert len(piv) == 6
    x = np.linalg.solve(M[piv, :6], np.c_[o.D[piv], -M[piv, 6:]])
    q = np.vstack((x, np.eye(8)[6:]))
    for d in range(1, 257):
        if np.max(abs(d * q - np.rint(d * q))) < 1e-8:
            break
    r = np.rint(d * q).astype(int)
    assert d % 2 == 0 and np.array_equal(M @ r, np.c_[o.D * d, np.zeros((10, 2), int)])
    assert (r[6:] == d * np.eye(8, dtype=int)[6:]).all()
    return np.vstack((r, np.zeros(8, int))), d // 2


if __name__ == "__main__":
    tables = []
    for j, v in enumerate(gen()):
        r, d = param8(v)
        tables.append([j, d, *r.ravel()])
    np.savetxt("n8", tables, fmt="%d")
    print("tables", len(tables), "max", abs(np.array(tables)[:, 2:]).max())
