#!/usr/bin/env python3
"""Independent exhaustive check for a four-edge provenance example.

Run with Python 3.8+ and no dependencies. Supply --details to see every
history's smallest certificates and each record's remaining query cost.
The coordinates are SR, RO, ST, TO. A 1 confirms transmission of the
tracked contribution, a 0 rules it out, and a ? leaves it open.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
import sys

EDGES = ("SR", "RO", "ST", "TO")
HISTORIES = tuple(map("".join, product("01", repeat=4)))
RECORDS = tuple(map("".join, product("01?", repeat=4)))


def path(edges):
    """Follow the available edges forward, starting at the source."""
    reached = {"S"}
    todo = ["S"]
    while todo:
        here = todo.pop()
        for u, v in edges:
            if u == here and v not in reached:
                reached.add(v)
                todo.append(v)
    return "O" in reached


def cut(record):
    """Try every source side containing S and excluding O."""
    for side in ("S", "SR", "ST", "SRT"):
        if all(b == "0" for (u, v), b in zip(EDGES, record)
               if u in side and v not in side):
            return True
    return False


def active(row):
    return [edge for edge, bit in zip(EDGES, row) if bit == "1"]


def fits(history, record):
    return all(b == "?" or a == b for a, b in zip(history, record))


def set_at(row, i, value):
    return row[:i] + value + row[i + 1:]


TRUTH = {h: path(active(h)) for h in HISTORIES}
MATCH = {r: [h for h in HISTORIES if fits(h, r)] for r in RECORDS}
POSSIBLE = {r: {TRUTH[h] for h in MATCH[r]} for r in RECORDS}


def costs(record):
    """Worst number of readings if edge i comes first, then optimal play."""
    return {i: 1 + max(depth(set_at(record, i, b)) for b in "01")
            for i, x in enumerate(record) if x == "?"}


@lru_cache(None)
def depth(record):
    """Minimize over all possible next questions, including irrelevant ones."""
    if len(POSSIBLE[record]) == 1:
        return 0
    return min(costs(record).values())


def relevant(record):
    """An edge matters if changing it alone can change the verdict."""
    return {i for i, x in enumerate(record) if x == "?" and
            any(TRUTH[set_at(h, i, "0")] != TRUTH[set_at(h, i, "1")]
                for h in MATCH[record])}


def irreducible(record):
    """A conclusive record that becomes ambiguous if any reading is lost."""
    return len(POSSIBLE[record]) == 1 and all(
        len(POSSIBLE[set_at(record, i, "?")]) == 2
        for i, b in enumerate(record) if b != "?")


def check(details):
    kinds, depths = Counter(), Counter()
    for r in RECORDS:
        possible = POSSIBLE[r]
        assert len(MATCH[r]) == 2 ** r.count("?")
        assert path(active(r)) == (possible == {True}), r
        assert cut(r) == (possible == {False}), r
        # The extreme completions realize every admissible verdict.
        assert possible == {TRUTH[r.replace("?", b)] for b in "01"}, r
        kind = {frozenset({True}): "path", frozenset({False}): "cut",
                frozenset({True, False}): "open"}[frozenset(possible)]
        kinds[kind] += 1
        d, needed = depth(r), relevant(r)
        depths[d] += 1
        assert d == len(needed), r
        if d:
            assert {i for i, cost in costs(r).items() if cost == d} == needed, r
        if details:
            print(r, kind, "remaining", d, "relevant", *(EDGES[i] for i in sorted(needed)))

    assert sum(TRUTH.values()) == 7 and len(HISTORIES) == 16
    assert kinds == {"path": 17, "cut": 25, "open": 39}
    assert depths == {0: 42, 1: 20, 2: 14, 3: 4, 4: 1}
    minimal = [r for r in RECORDS if irreducible(r)]
    assert set(minimal) == {"11??", "??11", "0?0?", "0??0", "?00?", "?0?0"}
    counts = Counter()
    for h in HISTORIES:
        matching = [r for r in minimal if fits(h, r)]
        assert matching and all(r.count("?") == 2 for r in matching), h
        counts[len(matching)] += 1
        if details:
            print(h, "path" if TRUTH[h] else "cut", "certificates", *matching)
    assert counts == {1: 10, 2: 5, 4: 1}
    print("Checked 16 histories and 81 partial records in order SR, RO, ST, TO.")
    print("Full histories: 7 with a path, 9 without one.")
    print("Partial records: 17 confirmed paths, 25 certified cuts, 39 open.")
    print("Minimax extra readings (0 through 4):", *(depths[i] for i in range(5)))
    print("Depth equals the number of relevant edges on all 81 records.")
    print("Minimal certificates:", *minimal)
    print("Every full history needs two readings as a certificate.")
    print("Finding one from scratch can require all four readings.")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O to enable the checks.")
    if sys.argv[1:] not in ([], ["--details"]):
        sys.exit("Usage: python3 controls.py [--details]")
    check(bool(sys.argv[1:]))
