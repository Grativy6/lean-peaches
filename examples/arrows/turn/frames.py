"""Finite reduction for an icosahedron with a free orientation.
All vectors use integer coefficients (x,y,z,u,v,w) for (x,y,z)+phi*(u,v,w).
The candidate vertices use a common denominator D, checked at division.
"""

from itertools import combinations, permutations, product
from collections import Counter, defaultdict

D = 30
O = (0, 0)
F = (
    (0, 1, 1, 0, 0, -1),
    (0, 1, -1, 0, 0, 1),
    (1, 0, 1, -1, 0, 0),
    (-1, 0, 1, 1, 0, 0),
    (1, 1, 0, 0, -1, 0),
    (1, -1, 0, 0, 1, 0),
)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c + b * d, a * d + b * c + b * d)


def sc(k, x):
    return tuple(k * a for a in x)


def neg(x):
    return sc(-1, x)


def lin(coeff, vec):
    return tuple(sum(k * y for k, y in zip(coeff, v)) for v in zip(*vec))


def times(k, x):
    a, b = k
    return tuple(a * i + b * j for i, j in zip(x, x[3:])) + tuple(
        b * i + (a + b) * j for i, j in zip(x, x[3:])
    )


def dot(a, b):
    x, y, z, u, v, w = a
    p, q, r, g, h, l = b
    t = u * g + v * h + w * l
    return (
        x * p + y * q + z * r + t,
        x * g + y * h + z * l + u * p + v * q + w * r + t,
    )


def cross(a, b):
    r = []
    for i, j in ((1, 2), (2, 0), (0, 1)):
        r.append(
            sub(
                mul((a[i], a[i + 3]), (b[j], b[j + 3])),
                mul((a[j], a[j + 3]), (b[i], b[i + 3])),
            )
        )
    return tuple(x for x, y in r) + tuple(y for x, y in r)


def sq(x):
    return dot(x, x)


def divide(x, d):
    assert d and all(i % d == 0 for i in x)
    return tuple(i // d for i in x)


def canon(x):
    return min(x, neg(x))


def det(M):
    if not M:
        return 1
    return sum(
        (-1) ** j * x * det([r[:j] + r[j + 1 :] for r in M[1:]])
        for j, x in enumerate(M[0])
        if x
    )


def adj(M):
    return [
        tuple(
            (-1) ** (i + j) * det([r[:i] + r[i + 1 :] for r in M[:j] + M[j + 1 :]])
            for j in range(len(M))
        )
        for i in range(len(M))
    ]


I = F + tuple(map(neg, F))
H = tuple(divide(lin(s, F), 2) for s in product((1, -1), repeat=6))
L = (3, -1)
full = 4095


def gram(u, v):
    return (sq(u), sq(v), dot(u, v))


def gaps(S):
    return {sub(u, v) for u in S for v in S if u != v}


def groups():
    # Every symmetry returned below permutes both I and H.
    table = [[dot(x, y) for y in F] for x in F]
    for p in permutations(range(6)):
        flags = [1] + [
            1 if table[0][j] == table[p[0]][p[j]] else -1 for j in range(1, 6)
        ]
        rows = tuple(sc(flags[i], F[k]) for i, k in enumerate(p))
        if not all(
            dot(rows[i], rows[j]) == table[i][j] for i, j in combinations(range(6), 2)
        ):
            continue
        yield rows
        yield tuple(map(neg, rows))


def rigid():
    # First verify the shared-chord argument; at most four vertex pairs
    # can point along a single direction.
    assert D == 30
    assert abs(det(F)) == 8 and len(set(H)) == 64
    assert all(sq(v) == L for v in I)
    assert L not in {sq(h) for h in H}
    cnt = Counter(sq(x) for x in H)
    assert cnt == {(3, 0): 20, (6, -3): 20, (2, 1): 12, (7, -4): 12}
    B = gaps(I)
    A = {x for x in gaps(H) if sq(x) in set(map(sq, B))}
    assert len(A) == 120 and len(B) == 72
    lines = Counter(
        sum(not any(cross(d, sub(a, b))) for a, b in combinations(I, 2)) for d in B
    )
    assert lines == {4: 60, 1: 12}
    print("Parallel pair counts over directed I chords", lines)
    # For each nonparallel ordered chord pair we can identify a frame by
    # the dot products of all vertices with u,v and u cross v.
    tags = defaultdict(dict)
    for u, v in permutations(sorted(B), 2):
        w = cross(u, v)
        if not any(w):
            continue
        key = tuple(sorted((dot(u, x), dot(v, x), dot(w, x)) for x in I))
        tags[gram(u, v)].setdefault(key, (u, v))
    reps = {}
    by_gram = defaultdict(list)
    for a, b in permutations(sorted(A), 2):
        by_gram[gram(a, b)].append((a, b))
    for j, rs in tags.items():
        for r, (u, v) in rs.items():
            n = cross(u, v)
            k = sq(n)
            f = (k[0] + k[1], -k[1])
            t = mul(k, f)[0]
            for a, b in by_gram[j]:
                c = cross(a, b)
                for sign in [1, -1]:

                    def image(x):
                        # Resolve x on the frame u,v,u cross v, then send
                        # that frame to a,b,sign*(a cross b).
                        y = add(
                            add(
                                times(dot(x, cross(v, n)), a),
                                times(dot(x, cross(n, u)), b),
                            ),
                            times(sc(sign, dot(x, n)), c),
                        )
                        return divide(sc(D, times(f, y)), t)

                    Y = tuple(map(image, I))
                    assert all(
                        dot(x, y) == sc(D * D, dot(I[i], I[j]))
                        for i, x in enumerate(Y)
                        for j, y in enumerate(Y[: i + 1])
                    )
                    reps.setdefault(tuple(sorted(Y)), Y)
    print(
        "Ordered chord-pair frames",
        sum(map(len, tags.values())),
        "Gram triples",
        len(tags),
        "placements",
        len(reps),
    )
    return reps


def orbits(reps):
    # The physical coordinates of each point have unique rational
    # coordinates on F. Reduce by actual symmetries of the six lines.
    G = list(groups())
    assert len(G) == 120
    d = det(F)
    Q = adj(F)
    assert [lin(row, Q) for row in F] == [
        tuple(int(i == j) * d for j in range(6)) for i in range(6)
    ]
    todo = set(reps)
    out = []
    assert len(todo) == 52
    # On a vertical-axis sweep the tip (p,0,1) must go to (pc,ps,1).
    # Multiply x and y by phi to recover c and s at the common scale D.
    sweep = set()
    for S in todo:
        for x, y, z, u, v, w in S:
            if (z, w) != (D, 0):
                continue
            c, s = mul((0, 1), (x, u)), mul((0, 1), (y, v))

            def positive(a, b):
                t = 2 * a + b
                if b == 0:
                    return t >= 0
                if t * b >= 0:
                    return b > 0
                return (t * t > 5 * b * b) == (t > 0)

            if not positive(*c) or not positive(*s):
                continue
            if add(mul(c, c), mul(s, s)) != (D * D, 0):
                continue
            if tuple(sorted(turn(c, s))) == S:
                sweep.add((c, s))
    assert sweep == {(c, s) for _, c, s in poses}
    print("Vertical quarter sweep", len(sweep), "exact stops")
    for n, c, s in poses:
        S = turn(c, s)
        assert tuple(sorted(S)) in todo
        C = [lin(a, Q) for a in S]
        orbit = {tuple(sorted(divide(lin(x, g), d) for x in C)) for g in G}
        assert orbit <= todo and len(orbit) == n
        todo -= orbit
        out.append((len(orbit), S))
    assert not todo
    print("Orbit sizes", [n for n, s in out])
    return out


def labelling(S):
    Z = defaultdict(int)
    for i, x in enumerate(S):
        for h in H:
            Z[sub(x, sc(D, h))] |= 1 << i
    assert all(sq(z) != sc(D * D, L) and any(z) for z in Z)
    # Reduce shifts modulo the lattice generated by F. All coordinates
    # here have common denominator D*abs(det(F)).
    Q = adj(F)
    m = abs(det(F)) * D
    residues = {tuple(t % m for t in lin(z, Q)) for z in Z}
    assert not any(
        tuple(t % m for t in add(a, b)) in residues
        for a, b in product(residues, repeat=2)
    )
    labels = defaultdict(list)
    for z, r in Z.items():
        labels[r].append(z)
    cost = {0: 0}

    def need(mask):
        if mask not in cost:
            cost[mask] = 1 + min(need(mask & ~q) for q in labels if q & (mask & -mask))
        return cost[mask]

    return Z, labels, need(full)


# Cosine and sine of the chosen vertical-axis representatives, scaled by 30.
poses = [
    (1, (30, 0), (0, 0)),
    (30, (-12, 24), (-6, 12)),
    (10, (-10, 20), (20, 0)),
    (6, (-6, 12), (-12, 24)),
    (5, (0, 0), (30, 0)),
]


def turn(c, s):
    assert add(mul(c, c), mul(s, s)) == (D * D, 0)
    return tuple(
        add(
            times(c, (x, y, 0, a, b, 0)),
            add(times(s, (-y, x, 0, -b, a, 0)), (0, 0, D * z, 0, 0, D * t)),
        )
        for x, y, z, a, b, t in I
    )
