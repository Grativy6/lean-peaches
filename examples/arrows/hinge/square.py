from frames import *
from itertools import product, combinations

V = set()
for x, y in combinations(H, 2):
    if sq(sub(x, y)) != sc(4, (4, -2)):
        continue
    z = neg(add(x, y))
    ortho = [
        t
        for t in H
        if sq(add(sc(2, t), z)) == sc(4, (4, -2))
        and dot(add(sc(2, t), z), sub(x, y)) == O
    ]
    assert len(ortho) == 2 and add(*ortho) == neg(z)
    V.add((z, tuple(sorted([x, y, *ortho]))))
A = adj(F)
D = det(F)
targets = [(-1, 0, 0, 1, 0, 0), (1, 0, 0, 0, 0, 0)]
G = list(groups())
assert {divide(sc(2, lin(lin(v, A), g)), D) for v in targets for g in G} == {
    z for z, _ in V
} and len(V) == 60
for z, Q in V:
    if z in [sc(2, v) for v in targets]:
        j = int(z[0] == 2)
        assert all(add(sc(2, x), z)[i] == 0 for x in Q for i in [j, 3 + j])
with open("square", "w") as out:
    for h, w, y in product(H, targets, H):
        cap = (
            3
            if any(cross(cross(h, w), cross(y, w)))
            or dot(
                cross(h, w), (-1, 0, 0, 1, 0, 0) if w[0] < 0 else (0, -1, 0, 0, 1, 0)
            )
            != O
            else 2
        )
        print(*h, *w, *y, int(w[0] > 0), cap, file=out)
