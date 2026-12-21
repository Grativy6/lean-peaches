from faces import *

short = {sub(a, b) for a, b in combinations(H, 2) if sq(sub(a, b)) == (8, -4)}
short |= {neg(v) for v in tuple(short)}
G = list(groups())


def pair(x):
    a, b, c = x
    return sub(a, b), sub(c, a)


test = {tuple(divide(lin(lin(v, A), g), d) for v in pair(i)) for g in G}
assert test == {(r, s) for r, s in permutations(short, 2) if dot(r, s) == (-4, 2)}
p0, p1, p2 = i
s0 = tuple(map(sum, zip(*i)))
u, v = pair(i)
left = [x for x in H if sub(x, u) in H and add(x, v) not in H]
right = [y for y in H if sub(y, v) in H and add(y, u) not in H]
assert len(test) == 120 and len(left) == len(right) == 8
print("Directed chord pairs", len(test), "starting points per side", len(left))
with open("edges", "w") as out:
    for h, x, y, k in product(H, left, right, (1, -1)):
        s = add(s0, sc(3, sub(x, p0)))
        w = sub(s, sc(3, add(x, y)))
        v = sub(w, s)
        # A rational multiple of h in H+H could be only zero or +/-2 h.
        assert all(sc(a, h) != v for a in [-6, 0, 6])
        n = (-1, -1, -1, 1, 1, 1)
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
        print(*h, *s, *w, k, cap, file=out)
