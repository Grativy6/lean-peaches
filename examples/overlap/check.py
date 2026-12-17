"""Enumerate exact overlaps, offsets and independent message classes on small sets."""
from math import comb
from collections import defaultdict
import argparse
import json
from pathlib import Path
import subprocess
import replay

HERE = Path(__file__).resolve().parent

def inspect(n):
    groups = defaultdict(list)
    for x in range(1 << n):
        groups[x.bit_count()].append(x)
    for r, first in groups.items():
        for s, second in groups.items():
            profiles = {tuple((x & y).bit_count() for y in second) for x in first}
            assert len(profiles) == (comb(n,r) if 0 < s < n else 1)
            lo, hi = max(0, r+s-n), min(r,s)
            possible = set(range(lo, hi+1))
            assert len(possible) == 1 + min(r,s,n-r,n-s)
            for row in profiles:
                assert set(row) == possible
                for k in row:
                    code = k - lo
                    assert 0 <= code < 1 << (hi-lo).bit_length()
                    assert lo + code == k
    return 4**n

def example(n,r,s):
    lo, hi = max(0,r+s-n),min(r,s)
    return dict(N=n, A=r, B=s, least=lo, greatest=hi, joint_bits=(hi-lo).bit_length(),
        left_bits=(comb(n,r)-1).bit_length() if 0 < s < n else 0,
        right_bits=(comb(n,s)-1).bit_length() if 0 < r < n else 0)

def check_index(reader):
    index = HERE / "chapter.json"
    entries = json.loads(index.read_text(encoding="utf-8"))["entries"]
    assert len(entries) == len({e["key"] for e in entries}) == 7
    for entry in entries:
        assert entry["declaration"] in replay.claims(HERE.parents[1] / entry["source"])
        if reader:
            found = subprocess.check_output(
                [reader, "--index", index, "--json", entry["key"]], text=True)
            assert json.loads(found) == entry


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The checks require Python assertions.")
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--reader", type=Path, help="also run clean-peaches-reader")
    reader = args.parse_args().reader
    check_index(reader.resolve() if reader else None)
    print("Seven reader keys matched" + (" and round-tripped." if reader else "."))
    pairs = sum(inspect(n) for n in range(10))
    assert pairs == 349525
    print(pairs, "ordered pairs through nine rows passed.")
    for r, s, target in [(8, 8, (4,15,15)), (16,16,(1,5,5)), (5,14,(2,13,10)), (17,8,(0,0,0))]:
        v = example(17,r,s)
        assert (v["joint_bits"],v["left_bits"],v["right_bits"]) == target
        print(v)
