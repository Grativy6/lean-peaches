"""A third sheet. Compare a sender who sees the reading with one who sees only the answer."""
import argparse
from collections import defaultdict
from itertools import product
import json
from math import gcd

from check import rows


def board(limit):
    subjects = {"aligned": "Which three ordered aligned rows?",
                "source": "Which positive d?",
                "selector": "Is there exactly one original dot at x=2 on the 11-sheet?"}
    states = []
    for d in range(1, limit+1):
        if gcd(d, 7*11*19) != 1:
            continue
        raw, aligned = zip(*(rows(p, d % p) for p in (7, 11, 19)))
        states.append({"id": f"d{d}", "reading": "/".join(raw), "answers": {
            "aligned": "/".join(aligned), "source": str(d),
            "selector": "yes" if raw[1][2] == "1" else "no"}})
    return {"questions": list(subjects), "subjects": subjects, "states": states}


def check():
    groups = defaultdict(dict)
    encoding = {}
    first_failure = {}
    for state in board(115)["states"]:
        raw = state["reading"]
        answer = state["answers"]["aligned"]
        d = int(state["answers"]["source"])
        lights = tuple(row[2] == "2" for row in answer.split("/"))
        # Recover the signs directly from the observed counts at column 2.
        signs = tuple(light == (rows(p, 1)[1][2] == "2") for light, p in zip(lights, (7, 11, 19)))
        assert encoding.setdefault(signs, answer) == answer
        assert len(set(encoding.values())) == len(encoding)
        assert signs == tuple(any(i*i % p == d % p for i in range(p)) for p in (7, 11, 19))
        choose = state["answers"]["selector"] == "yes"
        assert choose == (d*d % 11 == 4)
        box = groups[raw]
        assert signs not in box
        box[signs] = d
        if len(box) < 2:
            continue
        first_failure.setdefault("zero", d)
        if d <= 107:
            assert len({b == c for a, b, c in box}) == len(box)
        if d <= 114:
            assert len({c if choose else a for a, b, c in box}) == len(box)
        assert len({(b, c) for a, b, c in box}) == len(box)
        if len(box) > 2:
            first_failure.setdefault("one", d)
        # Enumerate every bit assignment on the eight possible aligned rows.
        if "answer_only" not in first_failure:
            works = False
            for bits in product((0, 1), repeat=8):
                code = dict(zip(product((False, True), repeat=3), bits))
                if all(len({code[s] for s in row}) == len(row) for row in groups.values()):
                    works = True
                    break
            if not works:
                first_failure["answer_only"] = d
    assert first_failure == {"zero": 48, "answer_only": 108, "one": 115}
    print("First failures", first_failure)
    for by_answer in groups.values():
        if len(by_answer) > 1:
            print(" / ".join(f"{d} {''.join('+' if x else '-' for x in s)}"
                             for s, d in by_answer.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--board", type=int, metavar="CAP")
    args = parser.parse_args()
    if args.board is not None:
        if args.board < 1:
            parser.error("Use a positive cap")
        print(json.dumps(board(args.board), indent=2))
    elif not __debug__:
        parser.error("Run without -O to keep the controls active")
    else:
        check()
