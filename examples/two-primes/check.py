"""Count solutions directly, or export a finite 7 and 11 board for either PEACHES reader."""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import json
from math import gcd, isqrt
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory


@lru_cache(None)
def rows(p, residue):
    # No character or sign calculation in the counts.
    raw = "".join(str(sum((y*y-x**3+residue**2*x) % p == 0 for y in range(p)))
                  for x in range(p))
    aligned = "".join(raw[u*residue % p] for u in range(p))
    return raw, aligned


def observe(d, p=7, q=11):
    (a, b), (c, e) = rows(p, d % p), rows(q, d % q)
    return a + "/" + c, b + "/" + e


def signs_agree(d):
    return (d % 7 in {x*x % 7 for x in range(7)}) == (d % 11 in {x*x % 11 for x in range(11)})


def board(cap):
    subjects = {"aligned": "Both ordered rows at x = d u",
                "parity": "Do the two square characters agree?", "source": "Which positive d?"}
    states = []
    for d in range(1, cap+1):
        if gcd(d, 77) == 1:
            raw, target = observe(d)
            states.append({"id": f"d{d}", "reading": raw, "answers": {
                "aligned": target, "parity": "same" if signs_agree(d) else "different",
                "source": str(d)}})
    return {"questions": list(subjects), "subjects": subjects, "states": states}


def scan(p, q):
    period = p*q
    groups, first, joint = defaultdict(set), {}, {}
    decode, max_answers = [{}, {}, {}], 0
    for d in range(1, period+2):
        if gcd(d, period) != 1:
            continue
        raw, target = observe(d, p, q)
        assert joint.setdefault((raw, target), d) == d % period
        groups[raw].add(target)
        first.setdefault(len(groups[raw]), d)
        max_answers = max(max_answers, len(groups[raw]))
        k = (max_answers-1).bit_length()
        left, right = (row[2] for row in target.split("/"))
        assert left in "02" and right in "02"
        word = (left == right, left == "2")
        for size in range(k, 3):
            assert decode[size].setdefault((raw, word[:size]), target) == target
    assert first == {1: 1, 2: (p+q)//2, 3: (period+1)//2, 4: (period+2*p+q)//2}, (p, q, first)
    assert len(joint) == (p-1)*(q-1) and all(len(s) == 4 for s in groups.values())
    return len(joint)


def local():
    def compatible(d, cap, held):
        return [i for i in range(1, cap+1) if gcd(i, 77) == 1 and held(i) == held(d)]

    def old(d):
        return observe(d)[0], signs_agree(d)

    assert compatible(2, 9, lambda i: observe(i)[0]) == [2, 9]
    assert compatible(17, 39, lambda i: observe(i)[0]) == [17, 38, 39]
    assert compatible(26, 51, lambda i: observe(i)[0]) == [26, 37, 40, 51]
    assert compatible(17, 39, old) == [17]
    assert compatible(38, 38, old) == [38] and compatible(38, 39, old) == [38, 39]
    assert compatible(17, 93, observe) == [17] and compatible(17, 94, observe) == [17, 94]
    assert compatible(1, 78, observe) == [1, 78]
    assert len({observe(i)[1] for i in range(1, 39) if gcd(i, 77) == 1}) == 4
    for d in [17, 38, 39]:
        raw, aligned = observe(d)
        print(d, raw, aligned, "same signs" if signs_agree(d) else "different signs")


def rust(reader):
    queries = decoded = 0
    with TemporaryDirectory() as folder:
        path = Path(folder) / "dots.json"
        for cap in [8, 9, 38, 39, 50, 51, 77, 78, 93, 94]:
            data = board(cap)
            path.write_text(json.dumps(data), encoding="utf8")
            for key in data["questions"]:
                groups = defaultdict(set)
                truth = {}
                for state in data["states"]:
                    ans = state["answers"][key]
                    groups[state["reading"]].add(ans)
                    truth[state["id"]] = (state["reading"], ans)
                k = max(map(len, groups.values()))
                if key == "aligned":
                    assert k == 1 + (cap >= 9) + (cap >= 39) + (cap >= 51)
                result = json.loads(check_output([reader, "--receipt", path, key]))
                assert result["fixed_width_bits"] == (k-1).bit_length() and result["labels_needed"] == k
                table = {r["reading"]: r["answers_in_label_order"] for r in result["decoder"]}
                assert {r["state"]: (r["reading"], table[r["reading"]][r["label"]])
                        for r in result["receipts"]} == truth
                decoded += len(truth)
                queries += 1
    print(queries, "Rust questions,", decoded, "decoded answers")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--board", type=int, metavar="CAP", help="Write the 7 and 11 JSON board to stdout")
    mode.add_argument("--reader", type=Path, help="Also test a local clean-peaches-reader executable")
    args = ap.parse_args()
    if args.board is not None:
        if args.board < 1:
            ap.error("A board needs at least one positive case.")
        print(json.dumps(board(args.board), indent=2))
        return
    if not __debug__:
        ap.error("Run without -O so checks stay enabled")
    primes = [p for p in range(7, 98, 4) if all(p % k for k in range(2, isqrt(p)+1))]
    counts = [scan(p, q) for p, q in combinations(primes, 2)]
    print(len(counts), "prime pairs,", sum(counts), "unit residues plus one wrap per pair")
    local()
    if args.reader:
        rust(args.reader.resolve())


if __name__ == "__main__":
    main()
