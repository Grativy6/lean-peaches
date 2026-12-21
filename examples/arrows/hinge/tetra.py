from faces import *
from math import gcd

root = (-2, 0, 0, 2, 0, 0)
second = (0, -2, 0, 0, 2, 0)
directions = {sub(x, y) for x in H for y in H if sq(sub(x, y)) == (8, -4)}


def action(v, g):
    return divide(lin(lin(v, A), g), d)


pairs = {(x, y) for x, y in permutations(directions, 2) if dot(x, y) == O}


def permute(a, b):
    return {(action(a, g), action(b, g)) for g in groups()}


assert permute(root, second) | permute(second, root) == pairs


def mid(w):
    return [add(x, y) for x, y in permutations(H, 2) if sub(x, y) == w]


def plan():
    n = (0, 0, -1, 0, 0, 1)
    for h, x, y, k in product(H, mid(root), mid(second), (1, -1)):
        v = add(x, y)
        assert not any(sc(j, h) == v for j in range(-4, 5))
        assert any((h[i] * v[j] - h[j] * v[i]) for i, j in combinations(range(6), 2))
        # Z = (-x + kn sqrt(2))/2, Z' = (-y - kn sqrt(2))/2.
        cap = 3 if dot(cross(h, v), x) != O or dot(cross(h, v), n) != O else 2
        yield (h, neg(x), sc(k, n), neg(y), sc(-k, n), 2, cap)


def tri():
    e = (-1, -1, -1, 1, 1, 1)
    for h, g, b, k in product(H, verts, H, (1, -1)):
        s = tuple(map(sum, zip(*g)))
        v = add(s, b)
        assert any(v)
        cap = 3 if dot(cross(h, v), s) != O or dot(cross(h, v), e) != O else 2
        if all(not any(cross(h, v)) for v in [s, e, b]):
            cap = 1
        yield (h, sc(-2, s), sc(k, e), sc(-6, b), sc(-3 * k, e), 6, cap)


def dependent():
    rows = set()
    for cols in combinations_with_replacement(product((0, 1), repeat=4), 5):
        x, y, u, v = tuple(zip(*cols))
        if min(map(sum, (x, y))) < 2 or not any(u) or not any(v) or u == v or x == y:
            continue
        data = extend((x, y, u))
        if not data or extend((x, y, u, v)):
            continue
        J, q = data
        a, b, c, d1, d2 = lin(v, J)
        if c != -3 * q:
            continue
        if (a - b) in [w * q for w in [-4, -2, 0, 2, 4]]:
            rows.add((a - b) // q)
    return rows


if __name__ == "__main__":
    assert dependent() == set()
    print("Tetrahedron, directed perpendicular short-chord pairs", len(pairs))
    with open("tetra", "w") as out:
        for func in [plan, tri]:
            for h, x, u, y, v, q, cap in func():
                print(*h, *x, *u, *y, *v, q, cap, file=out)
