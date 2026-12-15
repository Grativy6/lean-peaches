"""Rebuild the 866 histories. Optionally emit a complete or limited PEACHES board."""
import argparse
from collections import Counter, defaultdict
from itertools import product
import json

from visits import sender_view

OBSERVED = ("first", "second")
PRIMES = (7, 11, 19)


def board(move=107, sheets=3):
    subjects = {"first": "Earlier request", "second": "Current request", "then": "Earlier source",
                "now": "Current source", "history": "Ordered pair", "move": "Absolute change",
                "sheets": "Number of original sheets changed"}
    base = sender_view()["states"]
    states = []
    for left, right in product(base, repeat=2):
        if left["reading"] != right["reading"]:
            continue
        a, b = left["answers"], right["answers"]
        i, j = int(a["source"]), int(b["source"])
        distance = abs(i-j)
        count = sum(x != y for x, y in zip(a["desk"].split("/"), b["desk"].split("/"), strict=True))
        # Compare raw columns directly before checking the arithmetic shortcut.
        assert count == sum(distance % p != 0 for p in PRIMES)
        if distance <= move and count <= sheets:
            states.append({"id": f"d{i}-d{j}", "reading": left["reading"], "answers": {
                "first": a["first"], "second": b["second"], "then": str(i), "now": str(j),
                "history": f"{i} to {j}", "move": str(distance), "sheets": str(count)}})
    return {"questions": list(subjects), "subjects": subjects, "states": states}


def lookup(rows):
    return {int(r["answers"]["now"]): r for r in rows if r["answers"]["move"] == "0"}


def view(row):
    a = row["answers"]
    return row["reading"], a["first"], a["second"]


def table(rows, target, move, sheets):
    result = defaultdict(set)
    for row in rows:
        a = row["answers"]
        if int(a["move"]) <= move and int(a["sheets"]) <= sheets:
            result[view(row)].add(a[target])
    return dict(result)


def only(grouped):
    return {k: next(iter(v)) for k,v in grouped.items() if len(v) == 1}


def check():
    rows = board()["states"]
    assert len(rows) == 866 and len(lookup(rows)) == 80
    counts = Counter(int(r["answers"]["sheets"]) for r in rows)
    assert counts == {0: 80, 1: 22, 2: 358, 3: 406}
    assert {int(r["answers"]["move"]) for r in rows if r["answers"]["sheets"]=="1"} == {77}
    print("Histories by changed sheets", sorted(counts.items()))
    base = table(rows, "now", 0, 3)
    at1 = table(rows, "now", 1, 3)
    assert base.items() <= at1.items()
    assert {next(iter(v)) for k,v in at1.items() if k not in base} == {"50","51","61","62"}
    assert all(len(v) == 1 for k,v in at1.items() if k not in base)
    thresholds = {}
    for name, key in [("now", 43), ("then", 48), ("history", None)]:
        for step in range(108):
            fixed = only(table(rows, name, step, 3))
            assert bool(fixed) == ((step < key) if key else (step < 18 or 21 <= step < 43))
            if name == "history":
                for h in range(3):
                    assert view(lookup(rows)[39]) in only(table(rows, name, step, h))
    for k,d in only(base).items():
        thresholds[int(d)] = tuple(min(int(r["answers"]["move"]) for r in rows
            if view(r)==k and r["answers"][field]!=d) for field in ("then","now"))
    assert thresholds == {2:(3,3),8:(3,3),29:(6,6),30:(9,35),39:(9,4),43:(31,4)}
    print("Source, first competing past / present", sorted(thresholds.items()))
    for step in (0,1,3,6,17,18,20,21,42,43,47,48,107):
        g = [table(rows, name, step, 3) for name in ("then","now","history")]
        old = sum(k in only(g[1]) for k in only(base))
        print("Cap", step, "patterns", len(g[0]), "exact then / now / path",
              *(len(only(x)) for x in g), "old exact current retained", old)
    # Equal totals can hide which of the old comparisons survived.
    assert len(only(table(rows, "now", 6, 3))) == len(only(base)) == 6
    assert set(only(table(rows, "now", 6, 3)).values()) & set(only(base).values()) == {"30"}
    assert only(table(rows, "now", 6, 2))[view(lookup(rows)[29])] == "29"
    assert view(lookup(rows)[29]) not in only(table(rows, "now", 21, 2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--board", action="store_true", help="Print the finite JSON board")
    parser.add_argument("--move", type=int, help="Keep absolute changes at most this amount")
    parser.add_argument("--sheets", type=int, help="Keep at most this many changed original sheets")
    opts = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O to keep checks active")
    if opts.board:
        if any(x is not None and x < 0 for x in (opts.move,opts.sheets)):
            parser.error("Limits must be nonnegative")
        print(json.dumps(board(107 if opts.move is None else opts.move,
                               3 if opts.sheets is None else opts.sheets), indent=2))
    elif opts.move is not None or opts.sheets is not None:
        parser.error("Supply --board with limits")
    else:
        check()
