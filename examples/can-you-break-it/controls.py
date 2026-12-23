#!/usr/bin/env python3
"""Independent classroom checks for Can You Break It? Python 3.8+, offline.

Trays are sorted tuples, so equal pieces are interchangeable. Two routes
differ when at least one tray differs, even if their endpoints agree.
All counts concern these small examples. The Lean proofs cover the general rules.
"""

from collections import Counter
from itertools import combinations
from math import prod
import sys


LIMIT = 256


def splits(tray):
    """Replace exactly one entry by two factors of at least two."""
    result = set()
    for i, piece in enumerate(tray):
        for a in range(2, piece):
            b, remainder = divmod(piece, a)
            if remainder == 0 and a <= b:
                rest = tray[:i] + tray[i + 1:]
                result.add(tuple(sorted(rest + (a, b))))
    return result


def prime(n):
    return n >= 2 and all(n % d for d in range(2, n))


def check_routes(n):
    """Visit each sorted tray once, carrying counts for every path length."""
    top = (n,)
    frontier = {top: Counter({0: 1})}
    states = edges = 0
    endings = Counter()
    while frontier:
        next_level = {}
        for tray, lengths in frontier.items():
            states += 1
            assert min(tray) >= 2 and prod(tray) == n
            assert 2 ** len(tray) <= n
            assert set(lengths) == {len(tray) - 1}
            children = splits(tray)
            assert (not children) == all(map(prime, tray))
            if not children:
                for steps, count in lengths.items():
                    endings[tray, steps] += count
            for child in children:
                edges += 1
                assert prod(child) == n and len(child) == len(tray) + 1
                counts = next_level.setdefault(child, Counter())
                for steps, count in lengths.items():
                    counts[steps + 1] += count
        frontier = next_level

    # Exactly one final tray and one length, even when many routes end there.
    assert len(endings) == 1, (n, endings)
    ((last, steps), count), = endings.items()
    ceiling = n.bit_length() - 1
    assert steps == len(last) - 1 <= ceiling - 1
    tight = len(last) == ceiling
    assert tight == (n in (2 ** ceiling, 3 * 2 ** (ceiling - 1))), n
    return states, edges, count, last, steps, tight


def check_rewrites():
    path = [(24,), (2, 12), (3, 8), (4, 6), (2, 2, 6), (2, 3, 4), (2, 2, 2, 3)]
    assert len(set(path)) == 7
    assert all(prod(row) == 24 and min(row) >= 2 for row in path)
    moves = [b in splits(a) for a, b in zip(path, path[1:])]
    assert moves == [True, False, False, True, False, True]
    assert len(moves) > max(map(len, path)) == 4
    old, new = (3, 8), (2, 2, 6)
    assert prod(old) == prod(new) and len(new) == len(old) + 1
    assert new not in splits(old)
    print("24. Six changes, three genuine splits, seven distinct trays.")
    print("The jump from (3, 8) to (2, 2, 6) adds one entry but fails the split test.")


def report(n, required, tried):
    """A failed attempt and a completed negative checklist are distinct."""
    if any(n % p == 0 for p in tried):
        return "yes"
    if len(tried) == len(required):
        return "no"
    return "idk"


def check_reports(n):
    required = [p for p in range(2, n) if p * p <= n and prime(p)]
    matches = {p for p in required if n % p == 0}
    assert bool(matches) == (not prime(n))
    counts = Counter()
    for size in range(len(required) + 1):
        for tried in combinations(required, size):
            answer = report(n, required, tried)
            counts[answer] += 1
            missing = set(required).difference(tried)
            assert (answer == "yes") == bool(matches.intersection(tried))
            assert (answer == "no") == (prime(n) and not missing)
            assert (answer == "idk") == (bool(missing) and matches <= missing)
            if answer != "idk":
                for d in missing:
                    assert report(n, required, tried + (d,)) == answer
    assert sum(counts.values()) == 2 ** len(required)
    return counts


def main(details):
    check_rewrites()
    states = edges = routes = 0
    tight = []
    reports = Counter()
    for n in range(2, LIMIT + 1):
        s, e, c, last, steps, full = check_routes(n)
        states += s
        edges += e
        routes += c
        if full:
            tight.append(n)
        outcomes = check_reports(n)
        reports.update(outcomes)
        if details:
            print(f"  {n:3}   {steps} splits   {c:4} routes   {last}")
    print(f"From 2 through {LIMIT}. {states:,} sorted trays, {edges:,} split edges, "
          f"{routes:,} complete routes.")
    print("Every complete route from a given number reaches the same prime tray in the same number of splits.")
    print("Numbers meeting the factor ceiling exactly:", ", ".join(map(str, tight)))
    print(f"{sum(reports.values()):,} partial checklists. "
          f"Yes {reports['yes']:,}, no {reports['no']:,}, idk {reports['idk']:,}.")


if __name__ == "__main__":
    if not __debug__ or sys.argv[1:] not in ([], ["--details"]):
        raise SystemExit(f"Run python3 {sys.argv[0]} [--details] without -O.")
    main("--details" in sys.argv)
