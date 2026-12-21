"""Count relabeling-invariant sufficient bits. Python 3.10+ standard library.

Two calculations of the conflict edges are compared as sets. At seven
vertices a further check enumerates labeled graphs and the full orbit of
the example edge from Workshop 31. No Lean proof depends on this program.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import factorial


def canonical(g, colors=None):
    """Lexicographically minimize adjacency rows within invariant classes."""
    groups = defaultdict(list)
    for v, ns in enumerate(g):
        key = (len(ns), tuple(sorted(len(g[w]) for w in ns)))
        if colors is not None:
            key = (colors[v], key)
        groups[key].append(v)

    def encode(order):
        index = {u: i for i, u in enumerate(order)}
        return tuple(sum(1 << index[w] for w in g[v]) for v in order)

    choices = [permutations(groups[k]) for k in sorted(groups)]
    return min(encode(sum(p, ())) for p in product(*choices))


def decode(code):
    return [{j for j in range(len(code)) if bits >> j & 1} for bits in code]


def grow(catalog):
    """Deleting a spanning-tree leaf leaves a connected subcubic graph."""
    nxt = set()
    for code in catalog:
        g = decode(code)
        n = len(g)
        usable = [v for v in range(n) if len(g[v]) < 3]
        for k in (1, 2, 3):
            for attach in combinations(usable, k):
                h = [s | {n} if v in attach else s for v, s in enumerate(g)]
                nxt.add(canonical(h + [set(attach)]))
    return nxt


def distances(g, o):
    d = {o: 0}
    queue = [o]
    for v in queue:
        for u in g[v]:
            if u not in d:
                d[u] = d[v] + 1
                queue.append(u)
    return tuple(d[v] for v in range(len(g)))


def test(g, o, degree):
    return sum(any(len(g[v]) == degree for v in g[w]) for w in g[o]) == 1


def flexible(g):
    return all(test(g, o, 1) == test(g, o, 2) for o in range(len(g)))


def by_view(catalog):
    """Forget exactly the hidden-hidden edges. Color each vertex by its
    distance so the entire row is retained, including the named root at 0.
    Isomorphic rooted views can be aligned on one common label set.
    """
    buckets = defaultdict(lambda: (set(), set()))
    for code in catalog:
        g = decode(code)
        minimum = min(map(len, g))
        for o in range(len(g)):
            d = distances(g, o)
            visible = [ns if d[v] <= 2 else {w for w in ns if d[w] <= 2}
                       for v, ns in enumerate(g)]
            key = (tuple(sorted(d)), canonical(visible, d))
            buckets[key][test(g, o, minimum)].add(code)
    edges = {(a, b) for no, yes in buckets.values() for a in yes for b in no}
    assert all(min(map(len, decode(a))) > 1 and min(map(len, decode(b))) == 1
               for a, b in edges)
    return edges


def by_completion(catalog):
    """Rebuild every possible far side of each ambiguous leafless reading.
    For a conflict one world has leaves and one does not. The shared local
    degree-one test is false, so the leafless world must be the positive one.
    """
    edges = set()
    for a in catalog:
        g = decode(a)
        if min(map(len, g)) == 1:
            continue
        for o in range(len(g)):
            if not test(g, o, 2):
                continue
            d = distances(g, o)
            far = {v for v, depth in enumerate(d) if depth > 2}
            if len(far) < 2:
                continue
            pairs = [(u, v) for u, v in combinations(far, 2) if abs(d[u] - d[v]) <= 1]
            for mask in range(1 << len(pairs)):
                h = [ns - far if v in far else ns for v, ns in enumerate(g)]
                for j, (u, v) in enumerate(pairs):
                    if mask >> j & 1:
                        h[u].add(v)
                        h[v].add(u)
                if max(map(len, h)) > 3 or min(map(len, h)) != 1:
                    continue
                if any(not any(d[u] == d[v] - 1 for u in h[v]) for v in far):
                    continue
                assert distances(h, o) == d and not test(h, o, 1)
                b = canonical(h)
                assert b in catalog
                edges.add((a, b))
    return edges


def components(catalog, edges):
    adj = {a: set() for a in catalog}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    todo = set(catalog)
    while todo:
        block = [todo.pop()]
        for a in block:
            for b in adj[a] & todo:
                todo.remove(b)
                block.append(b)
        yield block


def check_seven(catalog, edges):
    """Independent label check via all 7! permutations. Compare those
    orbits to a direct generation of all connected labeled subcubic graphs.
    """
    n = 7
    perms = list(permutations(range(n)))
    maps = [tuple(sum(1 << p[i] for i in range(n) if m >> i & 1)
                  for m in range(1 << n)) for p in perms]

    def orbit(code):
        for p, lut in zip(perms, maps):
            rows = [0] * n
            for v in range(n):
                rows[p[v]] = lut[code[v]]
            yield tuple(rows)

    seen = set()
    sizes = Counter()
    for code in catalog:
        copies = set(orbit(code))
        assert seen.isdisjoint(copies)
        seen.update(copies)
        sizes[len(copies)] += 1

    # Obtain the same set by deciding edges at their lower-numbered end.
    rows = [0] * n

    def visit(i):
        if i == n:
            reached = {0}
            queue = [0]
            for v in queue:
                for w in range(n):
                    if rows[v] >> w & 1 and w not in reached:
                        reached.add(w)
                        queue.append(w)
            if len(reached) == n:
                seen.remove(tuple(rows))
            return
        options = [j for j in range(i + 1, n) if rows[j].bit_count() < 3]
        for k in range(int(not rows[i]), 4 - rows[i].bit_count()):
            for add in combinations(options, k):
                for j in add:
                    rows[i] ^= 1 << j
                    rows[j] ^= 1 << i
                visit(i + 1)
                for j in add:
                    rows[i] ^= 1 << j
                    rows[j] ^= 1 << i

    total = len(seen)
    visit(0)
    assert not seen and total == 150930
    a = (14, 21, 11, 5, 98, 80, 48)  # tips joined
    b = a[:5] + (16, 16)             # tips apart
    assert edges == {(canonical(decode(a)), canonical(decode(b)))}
    labeled = set(zip(orbit(a), orbit(b)))
    assert len(labeled) == len(set(orbit(a))) == len(set(orbit(b))) == 1260
    print("  all labeled worlds matched:", total)
    print("  orbit size -> number of types:", dict(sorted(sizes.items())))
    print("  copies of the conflict:", len(labeled), "stabilizer:", factorial(7) // len(labeled))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the cross-checks.")
    catalog = {(0,)}
    for n in range(2, 9):
        catalog = grow(catalog)
        if n < 3:
            continue
        edges = by_view(catalog)
        assert edges == by_completion(catalog)
        sizes = Counter(map(len, components(catalog, edges)))
        k = sum(sizes.values())
        f = sum(flexible(decode(c)) for c in catalog)
        print(f"n={n} types={len(catalog)} conflicts={len(edges)} "
              f"component_sizes={dict(sorted(sizes.items()))} all=2^{k} fixed=2^{f}")
        if n == 7:
            check_seven(catalog, edges)
            assert (len(catalog), sizes, f) == (64, {1: 62, 2: 1}, 11)
        if n == 8:
            assert (len(catalog), sizes, f) == (194, {1: 174, 2: 8, 4: 1}, 28)


if __name__ == "__main__":
    main()
