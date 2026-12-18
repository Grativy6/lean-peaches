"""Independent mask arithmetic for the fictional examples. Python 3.11+."""
import itertools as it
import json
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent


def check_cases():
    rows = json.loads((HERE / "cases.json").read_text())
    cases, widths = rows[:-1], rows[-1]
    assert widths == [comb(17,k) for k in range(18)]
    # Index by comparing whole strings in chair order, independently of Pascal recursion.
    for s in range(16):
        k = s.bit_count()
        ordered = sorted(f"{v:04b}"[::-1] for v in range(16) if v.bit_count() == k)
        rank = ordered.index(f"{s:04b}"[::-1])
        assert cases[s][:4] == [s,k,rank,24]
        valid = [int(s & y == s) for y in range(16)]
        assert cases[s][4:20] == valid
        for b in range(81):
            result = s
            for i in range(4):
                change = b//3**i % 3
                if change == 1:
                    result &= ~(1 << i)
                elif change == 2:
                    result |= (1 << i)
            assert cases[s][20+b] == result
    print("Lean vs independent arithmetic, 4 chairs: 16 ranks, 256 queries, 1,296 mixed batches.")
    print("Lean also rejected all 384 batches with one malformed entry among valid changes.")
    return widths


def layers(n):
    sets = [[] for _ in range(n+1)]
    for s in range(1 << n):
        sets[s.bit_count()].append(s)
    return sets


def small_rooms():
    seen = distances = 0
    for n in range(1,9):
        groups = layers(n)
        for k,states in enumerate(groups):
            reached = {s & ~y for s in states for y in range(1<<n)}
            assert reached == {t for t in range(1<<n) if t.bit_count() <= k}
            for r,queries in enumerate(groups):
                records = {}
                for s in states:
                    meet = (1<<n)-1
                    answers = 0
                    for i,y in enumerate(queries):
                        if s & ~y == 0:
                            meet &= y
                            answers |= 1 << i
                        seen += 1
                    if k <= r < n:
                        assert meet == s
                    assert answers.bit_count() == comb(n-k,n-r)
                    records[s] = answers
                assert len(set(records.values())) == (comb(n,k) if k <= r < n else 1)
                for s,t in it.combinations(states,2):
                    size = (s|t).bit_count()
                    d2 = (records[s]^records[t]).bit_count()
                    assert d2 == 2*(comb(n-k,n-r)-comb(n-size,n-r))
                    if r == n-1:
                        assert d2 == (s^t).bit_count()
                    distances += 1
    print(f"1 to 8 chairs: {seen:,} queries, {distances:,} pairwise squared distances, all layers.")


def seventeen(widths):
    n = 17
    layers17 = layers(n)
    full = (1<<n)-1
    tests = 0
    for k,states in enumerate(layers17):
        assert len(states) == widths[k]
        for s in states:
            recovered = 0
            for i in range(n):
                y = full ^ (1 << i)
                if s & ~y:
                    recovered |= 1 << i
                tests += 1
            assert s == recovered
    assert sum(widths[1:9]) == 65535
    assert sum(widths[1:]) == 131071
    assert sum(widths[2:]) == 131054
    assert [(sum(len(level) for level in layers(n)[2:])-1).bit_length()
            for n in range(2,9)] == [0,2,4,5,6,7,8]
    print(f"17 chairs: all {full+1:,} states recovered from {tests:,} leave-one-out answers.")
    print("Exactly k Nos / private labels / bits / dimension for k-Yes profiles")
    for k,c in enumerate(widths):
        print(f"{k:2}  {c:6,}  {(c-1).bit_length():2}  {c-1:6,}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    counts = check_cases()
    small_rooms()
    seventeen(counts)
