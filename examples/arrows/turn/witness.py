"""Exact quarter-turn witness in Z[phi,r] with r^2=10-4phi.
All positions and arrows returned by this file use denominator 2.
"""

from itertools import product, combinations
from collections import defaultdict, Counter
from pathlib import Path

zero = (0, 0, 0)
one = (2, 0, 0)
p = (-2, 2, 0)
phi = (0, 2, 0)
r = (0, 0, 1)
u = (1, 0, 0)


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def add(a, b):
    return tuple(plus(x, y) for x, y in zip(a, b))


def rev(a):
    return tuple(neg(v) for v in a)


def sub(a, b):
    return add(a, rev(b))


def sq(v):
    z = (0, 0, 0, 0)
    for a, b, c in v:
        z = plus(
            z,
            (
                a * a + b * b + 10 * c * c,
                2 * a * b + b * b - 4 * c * c,
                2 * a * c,
                2 * b * c,
            ),
        )
    return z


arrows = [
    (zero, one, neg(p)),
    (zero, one, p),
    (neg(p), zero, one),
    (p, zero, one),
    (neg(one), p, zero),
    (one, p, zero),
    (zero, neg(p), neg(one)),
    (r, u, neg(u)),
    (r, neg(u), u),
    (neg(r), u, u),
]
center = (zero, phi, one)


def rect(x, y):
    return [
        v
        for a, b in product([x, neg(x)], [y, neg(y)])
        for v in ((zero, a, b), (a, b, zero), (b, zero, a))
    ]


def box(x):
    return list(product((x, neg(x)), repeat=3))


def diags():
    return [
        (zero, p, p),
        (zero, p, neg(p)),
        (p, p, zero),
        (p, neg(p), zero),
        (p, zero, p),
        (neg(p), zero, p),
    ]


def mask(m):
    v = rev(center)
    for i, x in enumerate(arrows):
        if (m >> i) & 1:
            v = add(v, x)
    return v


def positions():
    pts = defaultdict(list)
    for m in range(1, 1024):
        pts[mask(m)].append(m)
    return pts


def check():
    assert all(sq(x) == (12, -4, 0, 0) for x in arrows)
    assert mask(63) == center
    pts = positions()
    counts = Counter(sq(v) for v in pts)
    assert sq(mask(0)) == (8, 4, 0, 0)
    assert counts[12, -6, 0, 0] == 0
    rays = diags()
    mid = rays + list(map(rev, rays))
    show = {
        "Cube": box(p),
        "Dodecahedron": box(one) + rect(p, phi),
        "Icosahedron": rect(p, one),
        "Midpoints": mid,
    }
    stats = {}
    for name, v in show.items():
        assert len(set(v)) == len(v) and all(x in pts for x in v)
        graph = [
            (i, j)
            for i, j in combinations(range(len(v)), 2)
            if sq(sub(v[i], v[j])) == (32, -16, 0, 0)
        ]
        stats[name] = (len(v), len(graph))
        print(name, len(v), len(graph), [pts[x][0] for x in v])
    assert stats == {
        "Cube": (8, 12),
        "Dodecahedron": (20, 30),
        "Icosahedron": (12, 30),
        "Midpoints": (12, 12),
    }
    pairable = {v for v in pts if sq(v) == (16, -8, 0, 0) and rev(v) in pts}
    assert pairable == set(mid)
    cube = show["Cube"]
    mids = [
        add(a, b) for a, b in combinations(cube, 2) if sq(sub(a, b)) == (32, -16, 0, 0)
    ]
    assert {add(x, x) for x in mid} == set(mids)
    print(
        "distinct positions",
        len(pts),
        "O radius",
        counts[16, -8, 0, 0],
        "O antipodes",
        len(pairable),
        "T radius",
        counts[12, -6, 0, 0],
    )
    assert len(pts) == 1023 and mask(0) not in pts
    return show, pts


def display():
    from frames import (
        D,
        poses,
        turn,
        H,
        labelling,
        sub as diff,
        sc,
        L,
        add as vadd,
        sq as norm,
    )
    from assignments import results
    from replay import delta, ksquare, sgn

    chosen = [
        [(30, 30, 30, 0, 0, 0), (-30, -30, -30, 0, 0, 0)],
        [
            (-24, -12, -30, -12, 24, 0),
            (-66, -48, 0, 12, 6, 0),
            (6, -12, 0, -12, -6, 0),
            (-30, 0, 0, 0, 0, 0),
            (-36, 12, -30, 12, -24, 0),
            (-24, -72, -30, 18, 24, 0),
            (-36, 12, -30, -18, -24, 0),
        ],
        [
            (-20, 20, -30, 0, -10, 0),
            (-30, -40, 0, 10, 10, 0),
            (0, -50, 0, -10, 20, 0),
            (-10, 10, -30, 0, -20, 0),
        ],
        [
            (-18, 24, 0, 6, -18, 0),
            (60, -30, 0, -30, 0, 0),
            (-60, 30, 0, 30, 0, 0),
            (18, -24, 0, -6, 18, 0),
        ],
        [(0, 30, 0, 0, 0, 0), (0, 0, 30, 0, 0, 0), (0, 30, 0, 0, -30, 0)],
    ]
    # For the tan(theta)=2 placement, put a=-x-y, b=t, c=x-y+t, d=y-t.
    # This leaves an actual non-K solution for t of squared length L.
    x, y, n_y, n_x = chosen[3]
    assert n_x == sc(-1, x) and n_y == sc(-1, y)
    assert norm(vadd(x, y)) == sc(D * D, L)
    extra = [sc(-1, vadd(x, y)) + (0,), (0,) * 6 + (D,), diff(x, y) + (D,), y + (-D,)]
    w = results(extra, D)
    assert len(w) == 2 and sgn(delta(w)) > 0 and not ksquare(delta(w))
    # t=(1, -10+5 phi, sqrt(59 phi-78))/4. Verify each arrow norm
    # times (4D)^2, using that all fixed third coordinates vanish.
    assert sgn((-78, 59)) > 0
    for row in extra:
        fixed, k = row[:6], row[6]
        assert fixed[2] == fixed[5] == 0
        xy = vadd(sc(4, fixed), sc(k, (1, -10, 0, 0, 5, 0)))
        assert vadd(norm(xy), sc(k * k, (-78, 59))) == sc(16 * D * D, L)
    print("Second real example at tan(theta)=2, shift masks cd, bd, acd, abd.")
    out = []
    for (n, c, s), zs in zip(poses, chosen):
        Y = turn(c, s)
        table, _, cost = labelling(Y)
        ids = [[i for i in range(12) if table[z] >> i & 1] for z in zs]
        assert sorted(i for g in ids for i in g) == list(range(12)) and cost == len(zs)
        if n == 6:
            # The two sets of five lie in planes normal to the pole axis.
            from frames import dot

            assert Y[ids[1][0]] == sc(-1, Y[ids[2][0]])
            for g in [ids[0], ids[3]]:
                assert len(g) == 5
                assert len({dot(Y[i], Y[ids[1][0]]) for i in g}) == 1
                assert Counter(
                    norm(diff(Y[i], Y[j])) for i, j in combinations(g, 2)
                ) == {sc(D * D, (8, -4)): 5, sc(D * D, (4, 0)): 5}
        # Show the shift vector and original point for each vertex.
        hh = [
            [H.index(tuple(div // D for div in diff(Y[i], z))) for i in g]
            for z, g in zip(zs, ids)
        ]
        for z, g, l in zip(zs, ids, hh):
            assert all(vadd(sc(D, H[h]), z) == Y[i] for i, h in zip(g, l))
        out.append(dict(orbit=n, cosine=c, sine=s, shifts=zs, groups=ids, base=hh))
    return out


def build():
    show, pts = check()
    views = display()
    # The last pose and the witness have to agree on the three groups.
    from frames import D, turn, poses, H

    Y = turn(*poses[-1][1:])
    for g, mask4 in zip(views[-1]["groups"], [10, 12, 13]):
        for i in g:
            v = Y[i]
            pt = tuple((v[j] * 2 // D, v[j + 3] * 2 // D, 0) for j in range(3))
            assert pt in show["Icosahedron"] and pts[pt][0] >> 6 == mask4
    return dict(
        angles=views,
        base=H,
        center=center,
        arrows=arrows,
        masks={name: [pts[v][0] for v in coords] for name, coords in show.items()},
    )


def serial():
    import json

    return json.dumps(build(), separators=(",", ":"))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    payload = serial()
    html = (Path(__file__).parent / "index.html").read_text(encoding="utf8")
    assert html.count("const data=" + payload + ";") == 1
    print("Figure records agree.")
