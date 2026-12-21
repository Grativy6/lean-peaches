"""Small independent arithmetic check on Room B's simultaneous minimum.

The first new bit still splits ordinary packets 2+2. The two paths
of interest are HC and CH followed by C. At a fork, the selected arm
gets zero, one or two whole cases from each nonquiet parent. The quiet
singleton keeps one on each selected arm with one spare HH hold.
"""
from collections import Counter, defaultdict
from itertools import product
from math import comb


def possible_allocations(size, choices):
    # A group owes exactly its size. Every 0 needs a 2 and vice versa.
    for empty in range(size//2, -1, -1):
        single = size-2*empty
        if (2 if empty else 0) + bool(single) <= choices:
            return [0]*empty + [1]*single + [2]*empty
    raise AssertionError("no budget")


def minimum(n, choices):
    # Build groups directly using individual integer histories. Bit 0 is oldest.
    after_hold = defaultdict(list)
    after_change = defaultdict(list)
    for p in range(1 << n):
        after_hold[p.bit_count(), p.bit_length()].append(p)
        after_change[p.bit_count()].append(p)
    x, y = {}, {}
    zeros_x = zeros_y = 0
    for members in after_hold.values():
        u = possible_allocations(len(members), choices)
        zeros_x += u.count(0)
        x.update(zip(members, u))
    for members in after_change.values():
        # Put zeros on parents with a positive x, last two units first.
        u = possible_allocations(len(members), choices)
        zeros_y += u.count(0)
        y.update(zip(sorted(members, key=lambda p: -x[p]), u))
    assert x[0] == y[0] == 1
    assert set(x) == set(y) and len(x) == 1 << n
    for arm, cells in ((x, after_hold), (y, after_change)):
        for pasts in cells.values():
            assert len({arm[p] for p in pasts}) <= choices
            assert sum(arm[p] for p in pasts) == len(pasts)
    count = sum(x[p] > 0 and y[p] > 0 for p in x)
    assert count == (1 << n)-zeros_x-zeros_y
    totals = Counter()
    for p in x:
        assert x[p]+y[p] >= 1
        if x[p] and y[p]:
            totals[p.bit_count()] += 1
    assert len(totals) == n+1
    # Completely separate counting by Pascal rows.
    row_sum = sum((z if choices == 2 else 1) for j in range(n+1) for i in range(j+1)
                  if (z := comb(j, i)) % 2)
    assert count*2 == row_sum+1
    return count


def small():
    # No disjointness assumption here. Optimize both arms together by brute force.
    for n in range(1,5):
        for choices in (2,3):
            actual = 0
            for f in range(n+1):
                group = [p for p in range(1 << n) if p.bit_count()==f]
                rows = [[i for i,p in enumerate(group) if p.bit_length()==r] for r in range(n+1)]
                def legal(a, indices):
                    return (sum(a[i] for i in indices)==len(indices) and
                            len({a[i] for i in indices})<=choices)
                pairs = list(product(range(3), repeat=len(group)))
                X = [x for x in pairs if all(legal(x,row) for row in rows)]
                Y = [y for y in pairs if legal(y,range(len(y)))]
                actual += min(sum(a*b > 0 for a,b in zip(x,y)) for x in X for y in Y)
            assert minimum(n, choices)==actual
    print("Small direct two-arm minimization, N=1..4, passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not use -O")
    small()
    print("observed gaps, turns, whole-case minimum, two-choice minimum")
    for i in range(18):
        a, b = minimum(i,3), minimum(i,2)
        if i == 16:
            assert (a,b)==(42,23376)
        print(i, i+1, a, b, sep=", ")
