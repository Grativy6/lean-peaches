"""Independent enumeration of five labelled instances and the overlapping hints. Python 3.10+."""
from collections import defaultdict
from itertools import combinations
import sys


def require(ok):
    if not ok:
        raise AssertionError("unexpected graph or count")


def worlds(n):
    """Include or exclude each potential edge. Prune only when degree would exceed 3."""
    pairs = list(combinations(range(n), 2))
    nbr = [0] * n

    def visit(i):
        if i == len(pairs):
            if all(nbr):
                yield tuple(nbr)
            return
        x, y = pairs[i]
        yield from visit(i + 1)
        if nbr[x].bit_count() < 3 and nbr[y].bit_count() < 3:
            nbr[x] += 1 << y
            nbr[y] += 1 << x
            yield from visit(i + 1)
            nbr[x] -= 1 << y
            nbr[y] -= 1 << x

    return visit(0)


def distances(g, o, labels):
    layer = seen = 1 << o
    row = []
    while layer:
        row.append(layer)
        nxt = 0
        for i in labels[layer]:
            nxt |= g[i]
        layer = nxt & ~seen
        seen |= layer
    return tuple(row) if seen == (1 << len(g)) - 1 else ()


def inspect(n, expected):
    labels = [[i for i in range(n) if m & (1 << i)] for m in range(1 << n)]
    groups = defaultdict(list)
    total = free = 0
    for g in worlds(n):
        d0 = distances(g, 0, labels)
        if not d0:
            continue
        total += 1
        deg = [row.bit_count() for row in g]
        low = min(deg)
        leaf = low == 1
        classes = [sum(1 << i for i in range(n) if deg[i] == d) for d in range(4)]
        flexible = True
        for o in range(n):
            def test(d):
                return sum(bool(g[w] & classes[d]) for w in labels[g[o]]) == 1
            yes = test(low)
            t1, t2 = test(1), test(2)
            require(yes == (t1 if leaf else t2))
            flexible &= t1 == t2
            ds = distances(g, o, labels) if o else d0
            seen = sum(ds[:3])
            # With at most one hidden label every edge has a visible endpoint.
            if seen.bit_count() + 2 <= n:
                key = (o, ds, tuple(g[i] for i in labels[seen]))
                groups[key].append((g, yes, leaf))
        free += flexible
    edges = set()
    for bucket in groups.values():
        for (a, ya, la), (b, yb, lb) in combinations(bucket, 2):
            if ya != yb:
                require(la != lb)
                edges.add(tuple(sorted((a, b))))
    active = {g for pair in edges for g in pair}
    # In just these instances every nontrivial component is one edge.
    require(len(active) == 2 * len(edges))
    c, z = len(edges), total - len(active)
    require((total, c, free) == expected)
    if n == 3:
        # Directly replay each of 16 codes at every named observer.
        gs = list(worlds(n))
        require(len(gs) == 4 and (2, 5, 2) in gs and (6, 5, 3) in gs)
        keep, general = 0, 0
        desk = {}
        for f in range(16):
            ok = True
            for i, g in enumerate(gs):
                degree = [r.bit_count() for r in g]
                bit = (f >> i) & 1
                for o in range(n):
                    def asks(d):
                        return sum(any(degree[u] == d for u in labels[g[w]])
                                   for w in labels[g[o]]) == 1
                    key = (o, distances(g, o, labels), g, bit)
                    yes = asks(min(degree))
                    ok &= asks(1 if bit else 2) == yes
                    require(desk.setdefault(key, yes) == yes)
                    if g == (2, 5, 2) and o == 0:
                        require(yes and asks(1) and not asks(2))
            keep += ok
            general += 1
        require((keep, general, len(desk)) == (2, 16, 24))
    if n == 7:
        for base in ((14, 21, 11, 5, 98), (14, 25, 9, 7, 98)):
            a = base + (16, 16)
            b = base + (80, 48)
            require((a, b) in edges)
            for g in [a, b]:
                require(distances(g, 0, labels) == (1, 14, 16, 96))
                require(g[0] == 14)
                deg = [r.bit_count() for r in g]
                hits = [w for w in labels[g[0]] if
                        any(deg[u] == min(deg) for u in labels[g[w]])]
                require(hits == ([] if g == a else [2 if g[1] == 21 else 3]))
    print(f"{n}  {total:6d}  {c:5d}  {z:6d}  {c+z:6d}  {free:6d}  {c:5d}  {int(c>0):1d}")


def pairs():
    """Each useful tag row is a four-switch orientation. Ignore repeats and order."""
    questions = list(combinations(range(4), 2))

    def missing(table):
        return [(i, j, a, b) for i, j in questions for a in [0, 1] for b in [0, 1]
                if not any((row >> i & 1, row >> j & 1) == (a, b) for row in table)]

    # Search every set of four or five distinct rows, including complements.
    four = [len(missing(t)) for t in combinations(range(16), 4)]
    five = [t for t in combinations(range(16), 5) if not missing(t)]
    base = (1, 2, 4, 8, 15)
    # Switch each column independently, keeping duplicate-free unordered rows.
    orbit = {tuple(sorted(x ^ mask for x in base)) for mask in range(16)}
    require(min(four) == 2 and len(five) == 16 and set(five) == orbit)
    require(len(missing((0, 7, 11, 12))) == 2)
    print(f"Hidden pair, 4 tags: {len(four)} sets, fewest missed requests {min(four)} of 24")
    print(f"Hidden pair, 5 tags: {len(five)} working sets. All flips of 1111 1000 0100 0010 0001")
    # The fifth row repairs exactly these requests in the interactive example.
    print("After removing 0001, missing (0-based columns, desired bits)", missing([15, 1, 2, 4]))


if __name__ == "__main__":
    print("R=2. Exponents of counts (base 2) for all and fixed. Extra tag widths in bits.")
    print("n  worlds  pairs  single     all   fixed  early  late")
    for n, row in enumerate([(4,0,1), (38,0,4), (472,0,232),
                              (7540,0,1210), (150930,1260,14640)], 3):
        if len(sys.argv) == 1 or str(n) in sys.argv[1:]:
            inspect(n, row)
    pairs()
