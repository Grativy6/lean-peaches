from frames import F, I, groups, lin, dot, det
from itertools import product, combinations, permutations
from math import gcd
from collections import Counter
import numpy as np, itertools as it

M = np.array([[dot(x, y)[1] for x in F] for y in F]) + np.eye(6, dtype=int)
assert np.array_equal(M @ M, 5 * np.eye(6))


def pivot(v):
    rows = []
    for x in v.tolist():
        for r, j in rows:
            if x[j]:
                x = [h * r[j] - k * x[j] for h, k in zip(x, r)]
                g = gcd(*x)
                if g:
                    x = [h // g for h in x]
        if any(x):
            rows.append((x, next(i for i, b in enumerate(x) if b)))
    return len(rows)


def subspaces():
    # k=4 λ=1 all ones or one doubled
    for ttt in [0, 1]:
        typ = (-1, 1) if ttt else (0, 1)
        basis = np.array(list(product(typ, repeat=6)))
        count = Counter()
        good = []
        for signs in (list(product([-1, 1], repeat=5)) if not ttt else [(-1,) * 5]):
            a = basis * np.array((-1,) + signs)
            u, v = np.triu_indices(len(a), 1)
            stack = np.stack([a[u], a[v], a[u] @ M, a[v] @ M], 1)
            J = stack @ stack.transpose(0, 2, 1)
            # Integral permutation expansion. Row norms squared <= 30.
            q = sum(
                ((-1) ** sum(p[i] > p[j] for i, j in combinations(range(4), 2)))
                * J[:, 0, p[0]]
                * J[:, 1, p[1]]
                * J[:, 2, p[2]]
                * J[:, 3, p[3]]
                for p in permutations(range(4))
            )
            J = J[q != 0]
            stack = stack[q != 0]
            q = q[q != 0]
            B = (np.linalg.inv(J) * q[:, None, None]).round().astype(int)
            assert abs(B).max() < 10**6 and np.array_equal(
                J @ B, q[:, None, None] * np.eye(4, dtype=int)
            )
            R = stack.transpose(0, 2, 1) @ B @ stack
            K = a @ R.transpose(0, 2, 1) == q[:, None, None] * a
            cols = K.all(-1)
            labs = set(tuple(r) for r in cols if r.sum() >= 4)
            for l in labs:
                A = a[list(l)]
                A = A[A.any(1)]
                if pivot(A) != 4:
                    continue
                count[len(A)] += 1
                good.append(A)
        print("good", ttt, len(good), count)

        yield good


def signcan(t):
    t = tuple(map(int, t))
    return min(t, tuple(-u for u in t))


def make():
    GG = list(groups())
    reps = [tuple(I.index(a) for a in G) for G in GG]

    def sym(MM):
        for P in reps:
            yield tuple(
                sorted(
                    tuple(int(v[j % 6] * (-1 if j >= 6 else 1)) for j in P) for v in MM
                )
            )

    for ty, rr in enumerate(subspaces()):
        keys = set()
        seen = set()
        for A in rr:
            if not np.all((abs(A) > 0).any(0)):
                continue
            for b in combinations(A, 4):
                B = np.array(b)
                if ty:
                    if len({signcan(r) for r in b}) < 4:
                        continue
                    b = tuple(sorted(tuple(map(int, r)) for r in b))
                else:
                    b = tuple(sorted(tuple(map(int, r)) for r in b))
                if b in seen:
                    continue
                if pivot(B) != 4:
                    continue
                if ty:
                    variants = set(sym(b))
                else:
                    C = np.vstack((B, np.zeros((1, 6), int)))
                    variants = set()
                    for p in reps:
                        rel = C[:, np.array(p) % 6] * np.array(
                            [1 - 2 * (x // 6) for x in p]
                        )
                        for j in range(5):
                            variants.add(
                                tuple(
                                    sorted(
                                        tuple(map(int, a))
                                        for a in (rel - rel[j])
                                        if a.any()
                                    )
                                )
                            )
                seen.update(variants)
                keys.add(b)
        out = []
        for B in sorted(keys):
            cols = np.array(B)
            dets = [det(cols[:, p].tolist()) for p in combinations(range(6), 4)]
            T = gcd(*dets)
            if not ty and any(
                det(w.tolist()) % (2 * T)
                for w in (
                    np.delete(np.vstack((cols, np.ones(6, int))), j, axis=1)
                    for j in range(6)
                )
            ):
                continue
            out.append((B, gcd(*dets), len({signcan(x) for x in cols.T})))
        print(ty, len(keys), Counter((d, v) for b, d, v in out))
        yield out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    from metric import metric
    from frames import gaps, H

    # All short chords are in one orbit; map them to (0,0,2p).
    image = {tuple(x - y for x, y in zip(g[1], g[0])) for g in groups()}
    assert image == {x for x in gaps(H) if dot(x, x) == (8, -4)}
    for ty, charts in enumerate(make()):
        counts = Counter()
        for b, h, _ in charts:
            for m, (o, ts, d) in metric(b, ty).items():
                for v in ts:
                    if not all(any(x) for x in v):
                        continue
                    assert ty == 0 and h == 1 and len(set(v)) == 2
                    assert sorted(Counter(v).values()) == [2, 2]
                    counts["two equal masks"] += 1
        print("After octahedron and tetrahedron height tests", ty, counts)
        assert counts["two equal masks"] == [12, 0][ty]
