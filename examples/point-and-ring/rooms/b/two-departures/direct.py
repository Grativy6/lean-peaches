"""Direct masks from per-person minimal routes. No row-count algorithm here."""
from itertools import product
from collections import defaultdict
from math import comb
import price
from refresh import largest


def individuals(n):
    intervals = [(1 << (j+1))-(1 << i) for i in range(n) for j in range(i, n)]
    # Use masks of *all* live-link sets. Two lists are equivalent for one
    # individual precisely when they give the same yes answers on all masks.
    antichains = {}
    for log in range(1 << len(intervals)):
        held = [req for i, req in enumerate(intervals) if log >> i & 1]
        replies = sum(1 << live for live in range(1 << n)
                      if any(live & req == req for req in held))
        if replies in antichains:
            antichains[replies] &= log
        else:
            antichains[replies] = log
    assert len(antichains) == comb(2*n+2, n+1)//(n+2)
    for replies, log in antichains.items():
        held = [x for i, x in enumerate(intervals) if log >> i & 1]
        assert replies == sum(1 << live for live in range(1 << n)
                              if any(live & req == req for req in held))
    return list(antichains.items())


def examine(n, m):
    # Exactly two withdrawals suffice here. Any smaller loss is answered
    # by OR over supersets of size two, since at least one person remains.
    groups = [defaultdict(set) for _ in range(2)]
    fixed = [defaultdict(set) for _ in range(2)]
    both = [defaultdict(set) for _ in range(2)]
    masks = individuals(n)
    cost = 1 << n
    for combo in product(masks, repeat=m):
        a, b, c = combo[0][0], combo[1][0], combo[2][0]
        if m == 4:
            d = combo[3][0]
            first = ((b | c | d) << (3*cost)) + ((a | c | d) << (2*cost))
            first += ((a | b | d) << cost) + (a | b | c)
            after_a = ((c | d) << (2*cost)) + ((b | d) << cost) + (b | c)
            after_ab = c | d
            second = (after_a << (3*cost)) + ((a | d) << (2*cost))
            second += ((a | c) << cost) + (a | b)
        else:
            first = ((b | c) << (2*cost)) + ((a | c) << cost) + (a | b)
            after_a = (c << cost) + b
            after_ab = c
            second = (after_a << cost) + a
        if not first:
            continue
        groups[1][first].add(second)
        fixed[1][first].add(after_a)
        both[1][first].add(after_ab)
        # Minimal routes for different people must be disjoint in the
        # single-supplier model, and if they are, those lists realize it.
        seen = 0
        for _, required in combo:
            if seen & required:
                break
            seen |= required
        else:
            groups[0][first].add(second)
            fixed[0][first].add(after_a)
            both[0][first].add(after_ab)
    print("chain", n, "names", m, "individual tuples", len(masks)**m)
    for shared in (False, True):
        expected = price.count(n, m, shared)
        menu = groups[shared]
        assert sum(map(len, menu.values())) == expected
        maximum = [max(map(len, g[shared].values())) for g in (groups, fixed, both)]
        if shared:
            all_yes = ((1 << (m*cost))-1)//((1 << cost)-1)*((1 << cost)-2)
            assert maximum == [len(g[shared][all_yes]) for g in (groups, fixed, both)]
            assert maximum == [largest(n, m, 1, h) for h in range(3)]
        print("shared", shared, "one loss", len(menu), "two losses", expected,
              "worst extra labels before / after A / after AB", *maximum)


if __name__ == "__main__":
    for n in (1, 2, 3, 4):
        for m in (3, 4):
            examine(n, m)
