"""Surviving originals. Standard Python 3.10+ with no network or package imports."""
from itertools import combinations, product
from math import gcd

RING = "AB BC CD DE EF FA".split()
TWIN = "AB BC CA DE EF FD".split()
NAMES = "ABCDEF"


def subsets(items, budget=None):
    for n in range(1 + (len(items) if budget is None else min(len(items), budget))):
        for group in combinations(items, n):
            yield frozenset(group)


def packet(x, *routes):
    """Each route needs all its names. One complete route suffices."""
    return x, tuple(map(frozenset, routes))


def pairs(tags):
    return [packet(0, "Z")] + [packet(1, set(NAMES) - set(tag)) for tag in tags]


def assigned(f):
    """The only one left after withdrawing supplier a is report f[a]."""
    whole = frozenset(range(len(f)))
    return [packet(1, whole, *(whole - {a} for a in whole if f[a] == i)) for i in range(len(f))]


def live(rows, gone):
    return frozenset(i for i, (_, paths) in enumerate(rows)
                     if any(req.isdisjoint(gone) for req in paths))


def counts(rows, gone):
    return tuple(sorted(rows[i][0] for i in live(rows, gone)))


def record(values):
    if not values:
        return None
    x = values[0]
    d = gcd(*(abs(v-x) for v in values))
    return (x % d if d else x, d)


def acceptable(rows, sources, budget=None):
    """Keep a fixed selection, then compare after identical withdrawals."""
    def read(ids):
        return record([rows[i][0] for i in ids])
    tests = [(seen, read(seen)) for gone in subsets(sources, budget)
             for seen in (live(rows, gone),)]
    return [s for s in subsets(range(len(rows))) if all(read(s & seen) == r for seen, r in tests)]


def shortest(rows, sources, budget=None):
    fits = acceptable(rows, sources, budget)
    return [sorted(s) for s in fits if len(s) == len(fits[0])]


def invert(table):
    """Keys are AVAILABLE supplier sets. Negative output rules out one route per row."""
    result = {}
    for w in sorted(table, key=len):
        result[w] = table[w] - sum(n for u, n in result.items() if u < w)
    return {u: n for u, n in result.items() if n}


def compare(a, b):
    """Two rows of one value under alternative routes. OR first, AND second."""
    (x, left), (y, right) = a, b
    if x != y:
        raise ValueError("Use equal values")
    return packet(x, *set(left + right)), packet(x, *{u | v for u in left for v in right})


def demo():
    a, b = map(pairs, (RING, TWIN))
    slots = NAMES + "Z"
    assert all(counts(a, g) == counts(b, g) for g in subsets(slots, 1))
    assert [counts(r, set("AC")) for r in (a, b)] == [(0,), (0, 1)]
    for rows in (a, b):
        best = shortest(rows, slots, 1)
        print("With zero at ID 0, cheapest selections", best)
    for n in range(1, 6):
        supply = range(n)
        table = {g: counts(assigned(tuple(supply)), g) for g in subsets(supply)}
        for target in list(subsets(supply))[1:]:
            f = [a if a in target else min(target) for a in supply]
            rows = assigned(f)
            assert all(counts(rows, g) == q for g, q in table.items())
            assert shortest(rows, supply, 1) == shortest(rows, supply) == [sorted(target)]
        print(n, "reports,", (1 << n)-1, "different unique minima on one count table")
    single = packet(1, "A"), packet(1, "B")
    pooled = compare(*single)
    assert all(counts(single, g) == counts(pooled, g) for g in subsets("AB"))
    assert [shortest(x, "AB") for x in (single, pooled)] == [[[0, 1]], [[0]]]
    print("A and B on different reports versus either on one and both on the other")
    print("By available names", {''.join(sorted(w)): len(live(pooled, set("AB")-w))
                                 for w in subsets("AB")})
    table = {w: len(live(pooled, set("AB")-w)) for w in subsets("AB")}
    assert invert(table) == {frozenset("A"): 1, frozenset("B"): 1}
    assert not live([packet(1)], set()) and live([packet(1, "")], set("AB")) == {0}
    print("Passed. One empty route works even after both losses. No route never works.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use standard Python with assertions")
    demo()
