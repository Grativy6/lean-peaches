"""Finite cross-checks. No external packages or proof oracle."""
from itertools import combinations, product
from functools import reduce
from operator import or_

def all_panels(m):
    """Unordered nonempty families of distinct, nonzero columns."""
    for mask in range(1, 1 << ((1 << m) - 1)):
        yield tuple(i for i in range(1, 1 << m) if mask & (1 << (i - 1)))

def tag(occupied):
    return reduce(or_, occupied, 0)

def check():
    for m, limit in enumerate((1, 2, 3, 6), start=1):
        maximum = 0
        for codes in all_panels(m):
            if all(a & b not in (a, b) for a, b in combinations(codes, 2)):
                maximum = max(maximum, len(codes))
        assert maximum == limit
        print(f"Fixed panel of {m} tests: maximum {maximum} sites")
    # Look for the exact obstruction with multi-occupant sets, not just pairs.
    panels = 0
    for labels in product(range(8), repeat=4):
        ambiguous = {tag(labels[i] for i in range(4) if mask >> i & 1)
                     for mask in range(16) if mask not in (1, 2, 4, 8)}
        eq = all(a not in ambiguous for a in labels)
        directed = all(labels) and all(a & b not in (a, b) for a, b in combinations(labels, 2))
        assert eq == directed
        panels += 1
    print(f"Verified the panel criterion on {panels} ordered 4-site panels, including repeats")
    records = 0
    for n in range(1, 13):
        for w in range(1 << n):
            occupants = [x for x in range(n) if (w >> x) & 1]
            addr = tag(occupants)
            verdict = bool(occupants) if addr == 0 else not any(x != addr for x in occupants)
            assert verdict == (len(occupants) == 1)
            records += 1
    print(f"Verified the adaptive rule on {records} worlds of sizes 1 to 12 sites")
    # Independent minimax decision search, no assumptions on the shape of a tree.
    from functools import lru_cache
    for n, expected in enumerate((0, 1, 2, 3, 3, 4)):
        universe = frozenset(range(1 << n))
        targets = frozenset(1 << i for i in range(n))
        yes = [frozenset(w for w in universe if w & probe)
               for probe in range(1, 1 << n)]
        @lru_cache(None)
        def wins(possible, depth):
            if possible <= targets or possible.isdisjoint(targets):
                return True
            if not depth:
                return False
            return any(wins(left, depth - 1) and wins(possible - left, depth - 1)
                       for hit in yes if (left := possible & hit) and left != possible)
        depth = next(d for d in range(n + 1) if wins(universe, d))
        assert depth == expected
        print(f"Independent minimax search: {n} sites need {depth} questions")
    assert tag([2, 1]) == tag([3]) and tag([16, 26]) == 26
    print("The three-site and 42-site counterfeits agree on every address bit.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled")
    check()
