"""Exact certificate for twelve equal arrows, at common edge 2.
Coordinates use numerator units of 1/12 in Q(sqrt(5),sqrt(2)).
Two additional formal vector slots record the components perpendicular
to (1,1,1). They cancel identically at every certified target.
"""

from pathlib import Path
from itertools import combinations, product
from collections import defaultdict, Counter
import json, sys


def sc(a=0, b=0, c=0, d=0):
    return a, b, c, d


O = sc()


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def inv(x):
    return tuple(-a for a in x)


def sub(x, y):
    return add(x, inv(y))


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (
        a * e + 5 * b * f + 2 * c * g + 10 * d * h,
        a * f + b * e + 2 * c * h + 2 * d * g,
        a * g + c * e + 5 * b * h + 5 * d * f,
        a * h + b * g + c * f + d * e,
    )


def scale(k, x):
    return tuple(k * i for i in x)


def sign5(a, b):
    if not b:
        return (a > 0) - (a < 0)
    if b < 0:
        return -sign5(-a, -b)
    return 1 if a >= 0 or a * a < 5 * b * b else -1


def sign(x):
    a, b, c, d = x
    l = sign5(a, b)
    r = sign5(c, d)
    if l == 0 or l == r:
        return r
    if not r:
        return l
    return l * sign5(a * a + 5 * b * b - 2 * c * c - 10 * d * d, 2 * a * b - 4 * c * d)


def plus(x, y):
    return tuple(map(add, x, y))


def neg(x):
    return tuple(map(inv, x))


def minus(x, y):
    return plus(x, neg(y))


def dot(x, y):
    return add(add(mul(x[0], y[0]), mul(x[1], y[1])), mul(x[2], y[2]))


def d2(x, y):
    return dot(minus(x, y), minus(x, y))


def cross(x, y):
    return tuple(
        sub(mul(x[i], y[j]), mul(x[j], y[i])) for i, j in [(1, 2), (2, 0), (0, 1)]
    )


Z = (O, O, O)
e = sc(12)
phi = sc(6, 6)
p = sub(phi, e)
L = sc(360, 72)  # 144(2+phi)
F = [
    (O, phi, inv(e)),
    (O, phi, e),
    (inv(e), O, phi),
    (e, O, phi),
    (inv(phi), e, O),
    (phi, e, O),
]
center = (O, add(e, phi), phi)
axes = (sc(3, -3, 3), sc(6, 2, -2), sc(3, 1, -1))


def plane():
    u, v, w = tuple(sub(L, scale(3, mul(a, a))) for a in axes)
    z = sub(w, add(u, v))
    det = sub(scale(4, mul(u, v)), mul(z, z))
    assert min(sign(u), sign(v), sign(w), sign(det)) > 0
    return [u, v, w, z, det]


def list_sums(u, v, w, z):
    # key: coefficient of A, coefficient of B, centered constant part
    rows = [(0, 0, x) for x in F]
    for (x, y), s in zip([(1, 0), (0, 1), (-1, -1)], axes):
        for k in (1, -1):
            rows.append((x, y, (scale(k, s),) * 3))

    def combine(a, b):
        return (a[0] + b[0], a[1] + b[1], plus(a[2], b[2]))

    pts = [(0, 0, neg(center))]
    for row in rows:
        pts += [combine(old, row) for old in pts]
    assert len(pts) == 4096 and pts[-1] == (0, 0, center)
    sums = defaultdict(list)
    circles = defaultdict(list)
    for m, (a, b, point) in enumerate(pts):
        if m and not (a or b):
            sums[point].append(m)
    for m, (i, j, t) in enumerate(pts):
        s = add(add(scale(i * i, u), scale(j * j, v)), scale(i * j, z))
        circles[add(add(t[0], t[1]), t[2])].append((m, t, s))
    return sums, circles


def cyc(a, b, c):
    return [(a, b, c), (b, c, a), (c, a, b)]


def box(x):
    return list(product([x, inv(x)], repeat=3))


def rect(x, y):
    return [v for a, b in product((x, inv(x)), (y, inv(y))) for v in cyc(O, a, b)]


def targets():
    z = sc(0, -4, 4)
    b = sc(6, -2, 2)
    o = [plus(v, (z,) * 3) for v in cyc(O, p, phi)]
    t = [plus(v, (b,) * 3) for v in cyc(inv(e), p, O)] + [(sc(0, 0, -6),) * 3]
    return {
        "Tetrahedron": t,
        "Octahedron": o + list(map(neg, o)),
        "Cube": box(e),
        "Icosahedron": rect(phi, e),
        "Dodecahedron": box(phi) + rect(e, add(phi, e)),
    }


def planes(x):
    families = set()
    for i, j, k in combinations(range(len(x)), 3):
        a = x[i]
        n = cross(minus(x[j], a), minus(x[k], a))
        assert n != Z
        t = [sign(dot(n, minus(b, a))) for b in x]
        assert any(t)
        if min(t) == 0 or max(t) == 0:
            families.add(tuple(i for i, u in enumerate(t) if u == 0))
    return sorted(families)


spec = {
    "Tetrahedron": (4, 6, 4, 3, 3, sc(216)),
    "Cube": (8, 12, 6, 3, 4, sc(432)),
    "Octahedron": (6, 12, 8, 4, 3, sc(288)),
    "Icosahedron": (12, 30, 20, 5, 3, L),
    "Dodecahedron": (20, 30, 12, 3, 5, sc(648, 216)),
}


def check():
    gram = plane()
    print(
        "Squared horizontal lengths and four times Gram determinant", gram[:3], gram[4]
    )
    assert all(dot(a, a) == L for a in F)
    sums, circles = list_sums(*gram[:4])
    required = [0] * 12
    out = {}
    allpts = set()
    for name, x in targets().items():
        n, r, f, deg, s, m = spec[name]
        assert len(set(x)) == len(x) == n and allpts.isdisjoint(x)
        allpts.update(x)
        assert all(v in sums and dot(v, v) == m for v in x)
        assert all(sum(t[j][k] for t in x) == 0 for j in range(3) for k in range(4))
        edges = set()
        for i, j in combinations(range(n), 2):
            a = sign(sub(d2(x[i], x[j]), sc(576)))
            assert a >= 0
            if a == 0:
                edges.add((i, j))
        faces = planes(x)
        assert len(edges) == r and len(faces) == f and n - r + f == 2
        ordered = []
        for face in faces:
            assert len(face) == s
            cycle = [face[0]]
            while len(cycle) < s:
                cycle.append(
                    min(
                        j
                        for j in face
                        if j not in cycle and tuple(sorted((j, cycle[-1]))) in edges
                    )
                )
            for a, b in combinations(face, 2):
                k = abs(cycle.index(a) - cycle.index(b))
                assert d2(x[a], x[b]) == (
                    sc(576) if k in [1, s - 1] else sc(1152) if s == 4 else sc(864, 288)
                )
            ordered.append(cycle)
        assert all(
            sum(i in q for q in edges) == sum(i in q for q in faces) == deg
            for i in range(n)
        )
        assert all(sum(a in q and b in q for q in faces) == 2 for a, b in edges)
        ids = [sorted(sums[v], key=lambda j: (j.bit_count(), j)) for v in x]
        for i, t in enumerate(x):
            key = add(add(t[0], t[1]), t[2])
            possible = {m for m, b, dist in circles[key] if d2(t, b) == dist}
            assert possible == set(ids[i])
            for j in range(12):
                if all(m >> j & 1 for m in possible):
                    required[j] += 1
        print(name, n, r, f, "masks", [v[0] for v in ids])
        out[name] = dict(points=x, groups=ids, edges=sorted(edges), faces=ordered)
    assert len(allpts) == 50
    print("50 corners, 90 edges, 50 faces. Common squared edge 4. Nonempty masks only.")
    assert all(required)
    print("Corners requiring each arrow, for every rotation", required)
    return dict(
        required=required, base=F, center=center, heights=axes, gram=gram, solids=out
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    text = json.dumps(check(), separators=(",", ":")) + "\n"
    f = Path(__file__).with_name("witness.json")
    if "--save" in sys.argv:
        with f.open("x", encoding="utf8", newline="\n") as h:
            h.write(text)
    assert f.read_bytes() == text.encode()
