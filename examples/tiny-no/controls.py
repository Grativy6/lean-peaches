#!/usr/bin/env python3
"""Finite checks for TinyNo. Python 3.8+, standard library only.

An entry in a transition table is (next state, current reply). The two
runs receive identical messages. Votes are nonnegative integer weights.
Run with --details for histograms and examples. All checks are offline.
"""
from collections import Counter, deque
from itertools import combinations, product
import sys


def first_difference(table, width, left, right):
    """Breadth-first search of state pairs with no assumed depth cutoff."""
    todo = deque([(left, right, 0)])
    seen = {(left, right)}
    while todo:
        a, b, depth = todo.popleft()
        for message in range(width):
            i, r = table[a * width + message]
            j, s = table[b * width + message]
            if r != s:
                return depth + 1
            if i > j:
                i, j = j, i
            if i != j and (i, j) not in seen:
                seen.add((i, j))
                todo.append((i, j, depth + 1))
    return None


def all_machines(n, width, details):
    """All labeled machines with this state count, alphabet and binary replies."""
    entries = tuple(product(range(n), range(2)))
    pairs = tuple(combinations(range(n), 2))
    distances = Counter()
    count = 0
    for table in product(entries, repeat=n * width):
        count += 1
        for x, y in pairs:
            d = first_difference(table, width, x, y)
            assert d is None or 1 <= d <= n - 1, (table, x, y, d)
            distances[d] += 1
    assert count == (2 * n) ** (n * width)
    assert sum(distances.values()) == count * len(pairs)
    assert all(distances[d] for d in range(1, n))
    if details:
        print(f"  {n} states, {width} messages, {count:,} machines")
        print(f"    indistinguishable pairs {distances[None]:,}")
        for d in range(1, n):
            print(f"    first difference at {d} messages for {distances[d]:,} pairs")
    return count, sum(distances.values())


def countdown(n):
    return tuple((max(i - 1, 0), int(i == 1)) for i in range(n) for _ in range(2))


def changed(table, x, y, depth):
    """Count different last replies and different whole traces at each level."""
    frontier = [(x, y, False)]
    for _ in range(depth):
        more = []
        different = 0
        for a, b, prior in frontier:
            for message in range(2):
                i, r = table[a * 2 + message]
                j, s = table[b * 2 + message]
                different += (r != s)
                more.append((i, j, prior or r != s))
        yield different, sum(ever for _, _, ever in more)
        frontier = more


def futures(details):
    persistent = tuple((i, i) for i in range(2) for _ in range(2))
    depth = 12
    always = list(changed(persistent, 1, 0, depth))
    assert always == [(2 ** d, 2 ** d) for d in range(1, depth + 1)]
    total = sum(last for last, _ in always)
    assert total == 2 ** (depth + 1) - 2
    for n in range(2, 258):
        table = countdown(n)
        assert first_difference(table, 2, 0, n - 1) == n - 1
        if n <= depth + 2:
            pulse = list(changed(table, n - 1, 0, depth))
            assert pulse == [(2 ** d if d == n - 1 else 0,
                              2 ** d if d >= n - 1 else 0)
                             for d in range(1, depth + 1)]
            if details and n == 5:
                print("  Five-state countdown. Columns are depth, changed last replies,"
                      " changed whole traces.")
                for d, (last, ever) in enumerate(pulse, 1):
                    print(f"    {d:2d} {last:5d} {ever:5d}")
    print("Countdown attains n - 1 for n from 2 through 257.")
    print(f"Persistent difference changes all {total:,} binary message prefixes "
          f"through depth {depth}. Delayed pulses checked separately.")


def votes(details):
    limit = 32
    # Each pair stores a total and the part removed from that side.
    options = [(total, cut) for total in range(limit + 1) for cut in range(total + 1)]
    count, strict, tie_break = 0, Counter(), Counter()
    for (a, x), (b, y) in product(options, repeat=2):
        after_a, after_b = a - x, b - y
        if after_a + after_b == 0:
            continue
        count += 1
        flip = a > b and after_a < after_b
        assert flip == (a > b and a + y < b + x)
        assert flip == (0 < a - b < x - y)
        if flip:
            strict[x + y] += 1
        # A gets every tie. The direction B to A can end at equality.
        before, after = a >= b, after_a >= after_b
        assert (before and not after) == (0 <= a - b < x - y)
        assert (not before and after) == (0 < b - a <= y - x)
        if before != after:
            tie_break[x + y] += 1
    assert count == len(options) ** 2 - (limit + 1) ** 2
    assert min(strict) == 2 and min(tie_break) == 1
    for k in list(range(1001)) + [10**6, 10**18]:
        # Drop one weight-two interpretation supporting A.
        a, b, x, y = k + 2, k + 1, 2, 0
        assert a > b and a - x < b - y
        assert (x + y) * k < a + b
    if details:
        print(f"  Strict A-to-B reversals {sum(strict.values()):,}")
        print(f"  Winner changes with ties awarded to A {sum(tie_break.values()):,}")
    print(f"Checked {count:,} admissible vote changes with each total from 0 to {limit}.")
    print("Minimum deleted integer weight is 2 for a strict reversal, "
          "1 when a tie may decide.")


if __name__ == "__main__":
    if not __debug__ or sys.argv[1:] not in ([], ["--details"]):
        raise SystemExit(f"Run python3 {sys.argv[0]} [--details] without -O.")
    verbose = "--details" in sys.argv
    counts = [all_machines(n, 2, verbose) for n in (1, 2, 3)]
    counts.append(all_machines(4, 1, verbose))
    print(f"Checked {sum(n for n, _ in counts):,} machines and "
          f"{sum(p for _, p in counts):,} unordered pairs of distinct states.")
    print("Two input symbols for 1 to 3 states, one input symbol for 4 states.")
    futures(verbose)
    votes(verbose)
