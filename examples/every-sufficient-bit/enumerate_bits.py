"""Exhaustive, labeled cross-check of the radius-two conflict graph. Python 3.10+."""
from collections import Counter
from itertools import combinations


def graphs(n):
    """Generate all subcubic graphs once by deciding edges at their lower endpoint."""
    rows = [0] * n

    def visit(i):
        if i == n:
            yield tuple(rows)
            return
        possible = [j for j in range(i + 1, n) if rows[j].bit_count() < 3]
        for k in range(int(not rows[i]), min(len(possible), 3 - rows[i].bit_count()) + 1):
            for targets in combinations(possible, k):
                for j in targets:
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
                yield from visit(i + 1)
                for j in targets:
                    rows[i] ^= 1 << j
                    rows[j] ^= 1 << i
    yield from visit(0)


def row(g, o, neighbors):
    dist = [-1] * len(g)
    dist[o] = 0
    todo = [o]
    for v in todo:
        for u in neighbors[g[v]]:
            if dist[u] < 0:
                dist[u] = dist[v] + 1
                todo.append(u)
    return tuple(dist)


def qualifying(g, deg, d):
    """Mask of N(A_d), where A_d is the degree-d class."""
    mask = 0
    for i, di in enumerate(deg):
        if di == d:
            mask |= g[i]
    return mask


def check(n):
    neighbors = [tuple(i for i in range(n) if m >> i & 1) for m in range(1 << n)]
    count = free = 0
    buckets = {}
    for g in graphs(n):
        first = row(g, 0, neighbors)
        if -1 in first:
            continue
        count += 1
        deg = tuple(r.bit_count() for r in g)
        a = qualifying(g, deg, min(deg))
        a1, a2 = qualifying(g, deg, 1), qualifying(g, deg, 2)
        leaf = min(deg) == 1
        forced = False
        for o, r in enumerate(g):
            yes = (a & r).bit_count() == 1
            test1, test2 = (a1 & r).bit_count() == 1, (a2 & r).bit_count() == 1
            assert yes == (test1 if leaf else test2)
            forced |= test1 != test2
            d = row(g, o, neighbors) if o else first
            if sum(i > 2 for i in d) < 2:
                # Every edge has at least one visible endpoint, so the graph is determined.
                continue
            key = (o, d, tuple(g[i] if di <= 2 else 0 for i, di in enumerate(d)))
            buckets.setdefault(key, ([], []))[yes].append(g)
        free += int(not forced)
    adj = {}
    for no, yes in buckets.values():
        for g in no:
            for h in yes:
                assert (min(g, key=int.bit_count).bit_count() == 1) != (
                    min(h, key=int.bit_count).bit_count() == 1)
                adj.setdefault(g, set()).add(h)
                adj.setdefault(h, set()).add(g)
    total = sum(map(len, adj.values())) // 2
    sizes = Counter()
    seen = set()
    for g in adj:
        if g in seen:
            continue
        todo = [g]
        seen.add(g)
        for v in todo:
            for u in adj[v] - seen:
                seen.add(u)
                todo.append(u)
        sizes[len(todo)] += 1
    c = count - len(adj) + sum(sizes.values())
    print(f"n={n} graphs={count} edges={total} isolates={count-len(adj)} "
          f"other_components={dict(sizes)} all_bits=2^{c} fixed_decoder_bits=2^{free}")
    assert all(len(hs) == 1 for hs in adj.values())
    if n == 7:
        # The two pairs of Seven.lean. All seven lists are bit masks.
        for start in ((14, 21, 11, 5, 98), (14, 25, 9, 7, 98)):
            g = start + (16, 16)
            h = start + (80, 48)
            assert adj[g] == {h} and adj[h] == {g}
            assert row(g, 0, neighbors) == row(h, 0, neighbors) == (0, 1, 1, 1, 2, 3, 3)
    return count, total, c, free


if __name__ == '__main__':
    expected = {3: (4, 0, 4, 1), 4: (38, 0, 38, 4), 5: (472, 0, 472, 232),
                6: (7540, 0, 7540, 1210), 7: (150930, 1260, 149670, 14640)}
    for n, want in expected.items():
        result = check(n)
        assert result == want
    print("All counts and both seven-label pairs verified.")
