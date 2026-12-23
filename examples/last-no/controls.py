#!/usr/bin/env python3
"""Independent finite checks for fixed shelf rules. Python 3.8+, standard library.

A page reveals 0 or 1. A record uses ? for unread positions. All completions
are possible except in the explicitly restricted example. Run with --details
for sample records and totals.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import sys


def words(alphabet, n):
    return map("".join, product(alphabet, repeat=n))


def completions(record):
    return map("".join, product(*("01" if x == "?" else x for x in record)))


def set_page(record, i, x):
    return record[:i] + x + record[i+1:]


def pivotal(labels, i):
    """An opposite pair in this record that differs only at i."""
    return any(b[i] == "0" and labels.get(set_page(b, i, "1"), y) != y
               for b, y in labels.items())


def depth(fixed, n):
    """Choose the next page. Pay for the more expensive possible answer."""
    @lru_cache(None)
    def cost(record):
        if fixed[record]:
            return 0
        return 1 + min(max(cost(set_page(record, i, bit)) for bit in "01")
                       for i, c in enumerate(record) if c == "?")
    return cost("?" * n)


def check(n, name, rule, stop, cert, details):
    fixed, best = {}, {}
    for record in words("01?", n):
        labels = {book: rule(book) for book in completions(record)}
        outcomes = set(labels.values())
        fixed[record] = len(outcomes) == 1
        one, zero, unknown = map(record.count, "10?")
        assert outcomes == stop(one, zero, unknown), (name, record, outcomes)
        for i, c in enumerate(record):
            if c == "?":
                assert pivotal(labels, i) == (not fixed[record]), (name, record, i)
        if fixed[record]:
            for book in labels:
                best[book] = min(best.get(book, n+1), one + zero)
    assert len(fixed) == 3**n and len(best) == 2**n
    assert all(length == cert(rule(book)) for book, length in best.items())
    d = depth(fixed, n)
    assert d == n
    if details:
        print(f"  {name:8} n={n}  resolved {sum(fixed.values())}/{3**n}"
              f"  certificate size -> books {dict(sorted(Counter(best.values()).items()))}"
              f"  worst depth {d}")


def uniform(details):
    for n in (1, 3, 5, 7, 9):
        for name, threshold in (("majority", n//2 + 1), ("any", 1)):
            check(n, name, lambda b: b.count("1") >= threshold,
                  lambda a, z, u: {a >= threshold, a + u >= threshold},
                  lambda yes: threshold if yes else n - threshold + 1, details)
        check(n, "parity", lambda b: b.count("1") % 2 == 1,
              lambda a, z, u: {False, True} if u else {a % 2 == 1},
              lambda yes: n, details)
    total = sum(3**n for n in (1, 3, 5, 7, 9))
    print(f"Majority, any 1 and parity. {total:,} records per rule, odd lengths 1 to 9.")
    print("Checked outcomes, every unread pivot, smallest certificates and optimal worst depth.")


def weighted(weights, details):
    """Thresholds cover every attainable score and one step beyond the top."""
    cases = 0
    for record in words("01?", len(weights)):
        scores = [sum(w for w, c in zip(weights, b) if c == "1")
                  for b in completions(record)]
        seen = sum(w for w, c in zip(weights, record) if c == "1")
        unseen = [w for w, c in zip(weights, record) if c == "?"]
        low = seen + sum(min(0, w) for w in unseen)
        high = seen + sum(max(0, w) for w in unseen)
        assert (min(scores), max(scores)) == (low, high)
        for t in range(sum(w for w in weights if w < 0),
                       sum(w for w in weights if w > 0) + 2):
            assert {s >= t for s in scores} == {low >= t, high >= t}
            cases += 1
    if details:
        print(f"  weights {weights}  {cases:,} record/threshold pairs")
    return cases


def dominant():
    """Positive, negative and zero weights can all be irrelevant."""
    weights = (7, -2, 0, 1, -1)
    labels = {b: sum(w for w, c in zip(weights, b) if c == "1") >= 4
              for b in words("01", len(weights))}
    assert all(y == (b[0] == "1") for b, y in labels.items())
    assert [i for i in range(len(weights)) if pivotal(labels, i)] == [0]
    print("At threshold 4 with weights (7, -2, 0, 1, -1), the first page alone decides.")


def restricted():
    """A promise can destroy the single-page pivot test."""
    legal = {"000": False, "111": True}
    assert len(set(legal.values())) == 2 and not any(pivotal(legal, i) for i in range(3))
    for record in words("01?", 3):
        ys = {legal[b] for b in completions(record) if b in legal}
        if "0" in record and "1" in record:
            assert not ys  # An impossible record earns neither shelf.
        elif record == "???":
            assert ys == {False, True}
        else:
            assert ys == {"1" in record}
    print("Restricted to 000 and 111. One page suffices, yet no one-page change is legal.")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Enable assertions by running without -O.")
    if sys.argv[1:] not in ([], ["--details"]):
        sys.exit("Usage: python3 controls.py [--details]")
    verbose = "--details" in sys.argv
    uniform(verbose)
    cases = sum(weighted(w, verbose) for w in ((7, -2, 0, 1, -1), (-3, 5, 2, -1, 0, 4, -2)))
    print(f"Signed weights. Exact lower and upper scores checked across {cases:,} record/threshold pairs.")
    dominant()
    restricted()
