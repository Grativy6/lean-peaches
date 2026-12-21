from frames import *
from math import gcd
from itertools import combinations_with_replacement
from collections import Counter

masks = [t for t in product((0, 1), repeat=5) if sum(t) > 0]


def normal(ms):
    return tuple((-1) ** i * det([v[:i] + v[i + 1 :] for v in ms]) for i in range(5))


def high():
    # All rank four binary row patterns. Every primitive null direction
    # arises from some independent four rows. Order columns and fix sign.
    vec = {b: normal(b) for b in combinations(masks, 4)}
    options = set()
    for x in vec.values():
        if not any(x):
            continue
        y = divide(x, gcd(*x))
        options.add(min(tuple(sorted(y)), tuple(sorted(neg(y)))))
    assert len(options) == 24
    stats = Counter()

    for x in sorted(options):
        if min(x) >= 0 or max(x) <= 0:
            continue
        rows = [m for m in masks if not sum(j * k for j, k in zip(m, x))]
        for k in range(4, min(len(rows), 9) + 1):
            for r in combinations(rows, k):
                if any(add(u, v) in r for u, v in combinations(r, 2)):
                    continue
                g = gcd(*(gcd(*vec[y]) for y in combinations(r, 4)))
                if not g:
                    continue
                if k > 8:
                    # Four independent columns separate the rows. Rank four
                    # modulo two follows since a 3-space holds <=7 nonzero
                    # binary vectors. Odd dependence now rules it out.
                    assert g % 2 == 1
                    continue
                stats[k, g] += 1
                if g % 2 == 0:
                    assert k < 8 and g == 2
                    assert x in [(-1, -1, 0, 1, 1), (-1, -1, 0, 0, 1), (-1, 0, 0, 0, 1)]
                    # Some inactive singleton enlarges the mask lattice to full index.
                    assert any(
                        any(gcd(*normal(a + (u,))) == 1 for a in combinations(r, 3))
                        for u in rows
                        if sum(u) == 1
                    )
    print("Rank four mask patterns by size and index", sorted(stats.items()))

    # Rank k <= 3. Project onto k independent coordinates. Addition
    # in the projection lifts to addition of the original rows.
    q = [s for s in product((0, 1), repeat=3) if any(s)]
    assert all(
        any(add(a, b) in S for a, b in combinations(S, 2)) for S in combinations(q, 5)
    )
    assert not any(
        (u * u + v * v) % 11 == 0 and (u or v) for u, v in product(range(11), repeat=2)
    )
    print("At most four useful masks in rank three.")


if __name__ == "__main__":
    high()
