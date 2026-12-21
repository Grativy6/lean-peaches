from frames import *
from gen import extend
from itertools import combinations_with_replacement

t = [
    k
    for k in combinations(H, 3)
    if all(sq(sub(a, b)) == (8, -4) for a, b in combinations(k, 2))
]
A = adj(F)
d = det(F)


def ctr(k):
    return tuple(sorted(sub(sc(3, a), tuple(map(sum, zip(*k)))) for a in k))


i = next(x for x in t if tuple(map(sum, zip(*x))) == (3, 3, 3, -1, -1, -1))
r = ctr(i)
verts = [x for x in t if ctr(x) == r]
assert len(t) == 160 and len(verts) == 8
assert {ctr(k) for k in t} == {
    tuple(sorted(divide(lin(lin(v, A), G), d) for v in r)) for G in groups()
}
assert len({ctr(k) for k in t}) == 20
assert all(sum(1 for j in t if ctr(j) == ctr(k)) == 8 for k in t)
assert all(sum(x) == 0 for x in [v[:3] for v in r] + [v[3:] for v in r])


def emit():
    q = {}
    for cols in combinations_with_replacement(product((0, 1), repeat=4), 5):
        a, b, u, v = tuple(zip(*cols))
        if min(map(sum, (a, b))) < 2 or not any(u) or not any(v) or a == b or u == v:
            continue
        data = extend((a, b, u, v))
        if data:
            J, c = data
            rec = tuple(
                sorted(
                    (
                        tuple((l[0] - l[1], *l[2:]))
                        if c > 0
                        else neg((l[0] - l[1], *l[2:]))
                    )
                    for l in J
                )
            )
            assert abs(c) <= 3 and max(abs(x) for row in rec for x in row) <= 6
            tags = (abs(c), rec)
            q[tags] = cols
    print("patterns", len(q))
    # use all ±u placements
    with open("two4", "w") as f:
        for c, rec in sorted(q):
            print(c, *(i for v in rec for i in v), file=f)
    # Z=d*n - centroid. Each required opposite can start at any of the 64 old points.
    with open("fullaxes", "w") as f:
        for h in H:
            for p in verts:
                s = tuple(map(sum, zip(*p)))
                for v0, k in product(
                    sorted({add(x, y) for x in p for y in H}), (1, -1)
                ):
                    w = sub(s, sc(3, v0))
                    n = (-1, -1, -1, 1, 1, 1)
                    v = sub(w, s)
                    cap = 3
                    if dot(cross(h, v), s) == dot(cross(h, v), n) == O:
                        cap = (
                            1
                            if (
                                not any(cross(h, v))
                                and not any(cross(h, n))
                                and not any(cross(h, s))
                            )
                            else 2
                        )
                    print(*h, *s, *w, k, cap, file=f)


def ax():
    G = list(groups())
    seen = set()
    Q = adj(F)
    d = det(F)
    n = (-1, -1, -1, 1, 1, 1)
    for h in H:
        for tri in verts:
            s = tuple(map(sum, zip(*tri)))
            for k in [1, -1]:
                u = sc(k, n)
                if (h, s, u) in seen:
                    continue
                yield h, s, k
                for g in G:

                    def tr(v):
                        return divide(lin(lin(v, Q), g), d)

                    for a, b in product([1, -1], repeat=2):
                        seen.add((sc(a, tr(h)), sc(b, tr(s)), sc(b, tr(u))))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Leave assertions enabled")
    emit()
    T = []

    for cols in combinations_with_replacement(product((0, 1), repeat=4), 5):
        x, y, u, v = tuple(zip(*cols))
        if min(map(sum, (x, y))) < 2 or not all([any(u), any(v)]) or u == v or x == y:
            continue
        A = extend((x, y, u))
        if not A or extend((x, y, u, v)):
            continue
        J, d = A
        a, b, c, r1, t1 = lin(v, J)
        if a != b or c != -d:
            continue
        assert abs(d) == 1
        q = tuple((d * (p[0] - p[1]), d * p[2], d * p[3], d * p[4]) for p in J)
        T.append(q)

    assert len(T) == 70 and len(list(ax())) == 120
    print("Dependent masks, axis cases", len(T), len(list(ax())))
    assert T[42] == (
        (0, 0, 1, 0),
        (0, 0, 0, 1),
        (1, -1, 0, 1),
        (1, 1, 1, 0),
        (-1, 0, -1, -1),
    )
    assert all(abs(k) <= 1 for v in T for row in v for k in row[2:])
    with open("ntri", "w") as f:
        for q in T:
            print(*(k for row in q for k in row), file=f)
    with open("caxes", "w") as f:
        for h, s, k in ax():
            print(k, *h, *s, file=f)
