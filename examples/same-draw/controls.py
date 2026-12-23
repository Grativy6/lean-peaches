#!/usr/bin/env python3
"""Offline checks for The Same Draw. Python 3.8+, standard library only.

A bit at position d records the outcome at draw d. Probe sets are fixed
before the comparison. Run with --details for counts at each size.
"""
from itertools import combinations
import sys


def outcomes(n):
    """Build every threshold's complete reply table one draw at a time."""
    rows = [sum(1 << d for d in range(n) if d < p) for p in range(n + 1)]
    for p, left in enumerate(rows):
        for q, right in enumerate(rows):
            actual = [d for d in range(n) if ((left ^ right) >> d) & 1]
            assert actual == list(range(min(p, q), max(p, q))), (n, p, q)
    return rows


def exhaustive(limit, details):
    sets = cases = pairs = 0
    for n in range(limit + 1):
        rows = outcomes(n)
        full = (1 << n) - 1
        required = [sum(1 << d for d in (p - 1, p) if 0 <= d < n)
                    for p in range(n + 1)]
        best = [n + 1] * len(rows)
        universal = []
        for probes in range(1 << n):
            observed = [row & probes for row in rows]
            for p, reply in enumerate(observed):
                # Compare this reply with every possible alternative.
                unique = observed.count(reply) == 1
                assert unique == (probes & required[p] == required[p]), (n, p, probes)
                if unique:
                    best[p] = min(best[p], bin(probes).count("1"))
            if len(set(observed)) == len(rows):
                universal.append(probes)
        assert universal == [full]
        assert best == [int(p > 0) + int(p < n) for p in range(n + 1)]
        sets += 1 << n
        cases += (1 << n) * len(rows)
        pairs += (1 << n) * len(rows) ** 2
        if details:
            print(f"  N = {n:2d}   {1 << n:5,d} probe sets   minimum sizes {best}")
    print(f"N = 0 through {limit}. Checked {sets:,} probe sets and {cases:,} reference cases.")
    print(f"Compared {pairs:,} ordered threshold pairs across those sets, including ties.")


def hundred():
    n, p = 100, 60
    rows = outcomes(n)
    full = (1 << n) - 1
    changed = rows[p] ^ rows[80]
    assert not changed & (1 << 42) and changed & (1 << 70)
    assert bin(changed).count("1") == 20

    def isolates(probes):
        return sum((row & probes) == (rows[p] & probes) for row in rows) == 1

    winners = []
    for size in range(3):
        for ds in combinations(range(n), size):
            if isolates(sum(1 << d for d in ds)):
                winners.append(ds)
    assert winners == [(59, 60)]
    # Omitting a mandatory draw fails even if every other draw is used.
    assert len(set(rows)) == n + 1
    for d in range(n):
        rest = full ^ (1 << d)
        assert isolates(rest) == (d not in winners[0])
        assert rows[d] & rest == rows[d + 1] & rest
    print("N = 100. Thresholds 60 and 80 agree at 42 and differ at 70. Exactly 20 draws change.")
    print("Only {59, 60} isolates 60 among all 5,051 sets of at most two draws.")
    print("Each of the 100 single omissions hides an adjacent pair of thresholds.")


if __name__ == "__main__":
    if not __debug__ or sys.argv[1:] not in ([], ["--details"]):
        raise SystemExit(f"Run python3 {sys.argv[0]} [--details] without -O.")
    exhaustive(12, "--details" in sys.argv)
    hundred()
