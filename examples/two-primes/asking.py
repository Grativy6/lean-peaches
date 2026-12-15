"""Count the active desks and check two questions using the actual ordered rows."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import json

from third import board

PRIMES = 7, 11, 19


def signs(aligned):
    # At u=2 the right side is 6 d³. Correct for the character of 6.
    return tuple((row[2] == "2") == any(i*i % p == 6 for i in range(p))
                 for row, p in zip(aligned.split("/"), PRIMES, strict=True))


def reply(q, g):
    return g[0] if q == "blue" else g in {(0, 0, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0)}


def schedule():
    data = board(114)
    for field, caption in [("heads", "Which question on heads?"), ("tails", "Which question on tails?")]:
        data["subjects"][field] = caption
        data["questions"].append(field)
    for row in data["states"]:
        _, mid, last = row["reading"].split("/")
        turn = mid[4] == "1"
        row["answers"]["heads"] = "blue" if turn or last[9] == "0" else "green"
        row["answers"]["tails"] = "green" if turn or last[9] != "0" else "blue"
    return data


def expanded():
    # Add exactly the two additional raw readings. The auditor may see d,
    # the caller uses only the original count rows to test membership.
    data = schedule()
    rows = data["states"]
    groups = Counter(r["reading"] for r in rows)
    extras = {r["reading"] for r in rows if r["id"] in {"d2", "d30"}}
    data["states"] = [r for r in rows if groups[r["reading"]] > 1 or r["reading"] in extras]
    return data


def check():
    rows = schedule()["states"]
    groups = defaultdict(set)
    for r in rows:
        groups[r["reading"]].add(r["answers"]["aligned"])
    active = [r for r in rows if len(groups[r["reading"]]) > 1]
    assert (len(rows), len(groups), len(active)) == (83, 75, 16)
    records = {}
    decoder = {}
    for r in active:
        a = r["answers"]
        d, g = int(a["source"]), signs(a["aligned"])
        assert g == tuple(any(i*i % p == d % p for i in range(p)) for p in PRIMES)
        qs = a["heads"], a["tails"]
        for q in qs:
            key = r["reading"], q, reply(q, g)
            assert decoder.setdefault(key, a["aligned"]) == a["aligned"]
        records[d] = g, qs
    print(len(rows), "sources,", len(active), "callers. Every offered question decodes.")
    partners = defaultdict(list)
    revised = expanded()["states"]
    assert {r["id"] for r in revised} == {r["id"] for r in active} | {"d2", "d30"}
    for r in revised:
        a = r["answers"]
        # In this experiment only the tails rule is used.
        partners[a["aligned"], a["tails"]].append(int(a["source"]))
    assert len(partners) == 9 and all(len(v) == 2 for v in partners.values())
    print("With 2 and 30", *partners.values())
    counts = Counter(g for g, _ in records.values())
    assert [d for d, (g, _) in records.items() if counts[g] == 1] == [39]
    # Enumerate actual transcripts. A competitor has to support the whole trace.
    for n in range(1, 9):
        at_risk = {}
        for d, (g, qs) in records.items():
            trials = list(product(qs, repeat=n))
            def identified(t):
                return all(d == e or g != h or not set(t) <= set(other)
                           for e, (h, other) in records.items())
            risk = Fraction(sum(map(identified, trials)), len(trials))
            replay = Fraction(sum(identified((q,)*n) for q in qs), 2)
            if risk:
                at_risk[d] = risk, replay
        pair = 1-Fraction(1, 2**n), Fraction(1, 2)
        assert at_risk == {29: pair, 48: pair, 39: (1, 1)}
        print(n, "visits, 29 and 48 with fresh choices", pair[0], "and reuse", pair[1])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--board", action="store_true", help="Print the full board for CLEAN PEACHES")
    mode.add_argument("--expanded", action="store_true", help="Print just the 18 callers. Use --all and --ask tails")
    args = parser.parse_args()
    if args.board or args.expanded:
        print(json.dumps(expanded() if args.expanded else schedule(), indent=2))
    elif not __debug__:
        parser.error("Run without -O to keep the checks active")
    else:
        check()
