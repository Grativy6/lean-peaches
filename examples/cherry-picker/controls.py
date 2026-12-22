"""Finite checks for truthful selection. Run with Python 3, no packages needed.

Positions are fixed run IDs. A 1 is a pass, a 0 is a failure, and None is
an unreported outcome. Every admissible report retains at least one outcome.
"""

from fractions import Fraction
from itertools import combinations, product


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def hide(batch, positions):
    return tuple(None if i in positions else b for i, b in enumerate(batch))


def facts(batch, report, k):
    """Ground truth from the complete labelled batch and the published rows."""
    check(len(batch) == len(report), batch, report)
    check(all(x is None or x == b for b, x in zip(batch, report)), batch, report)
    shown = tuple(b for b in report if b is not None)
    check(shown and len(batch) - len(shown) <= k, batch, report, k)
    hidden_failures = sum(b == 0 and x is None for b, x in zip(batch, report))
    inflated = Fraction(sum(shown), len(shown)) > Fraction(sum(batch), len(batch))
    return hidden_failures, hidden_failures > 0, inflated


def trial(n, k):
    d = min(k + 1, n)
    observations = {}
    histories = 0
    for batch in product((0, 1), repeat=n):
        tag = batch.count(0) % d
        for size in range(n):
            if size > k:
                continue
            for holes in combinations(range(n), size):
                report = hide(batch, holes)
                truth = facts(batch, report, k)
                previous = observations.setdefault((report, tag), truth)
                check(previous == truth, batch, report, tag, previous, truth)
                # The decoder can see only the tag and the published report.
                missing = (tag - report.count(0)) % d
                shown_passes = report.count(1)
                total_passes = n - report.count(0) - missing
                up = n * shown_passes > (n - report.count(None)) * total_passes
                check((missing, missing > 0, up) == truth, n, k, batch, report)
                histories += 1

    if k >= n - 1:
        check(histories == 2 ** n * (2 ** n - 1), n, k, histories)

    # Every pair in this family agrees on a possible report but disagrees
    # on BOTH verdicts. Even a label-sensitive tag must separate every pair.
    family = [(0,) * i + (1,) * (n - i) for i in range(d)]
    forced_pairs = 0
    for i, j in combinations(range(d), 2):
        left, right = family[i], family[j]
        report = hide(left, range(i, j))
        check(report == hide(right, range(i, j)), n, k, i, j)
        check(facts(left, report, k) == (0, False, False), n, k, i, j)
        check(facts(right, report, k) == (j - i, True, True), n, k, i, j)
        forced_pairs += 1
    return histories, len(observations), forced_pairs


def main():
    totals = [0, 0, 0]
    cases = 0
    for n in range(1, 9):
        # All k >= n-1 permit exactly the same nonempty reports.
        for k in range(n + 2):
            counts = trial(n, k)
            totals = [a + b for a, b in zip(totals, counts)]
            cases += 1
    print("PASS for N = 1..8 and k = 0..N+1 ({} cases)".format(cases))
    print("{} histories, {} distinct observations, {} forced pairs".format(*totals))


if __name__ == "__main__":
    main()
