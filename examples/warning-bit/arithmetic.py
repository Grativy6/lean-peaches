"""Independent finite controls for the nine-swap row and the ten-column reader."""
from itertools import combinations
from math import comb
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Enable Python checks")
here = Path(__file__).resolve().parent


def count(n, k):
    return sum(comb(n, i) for i in range(k+1))


def listed(n, k):
    if k == 0:
        return n > 0
    if k == 1:
        return n >= 3 and (n+1).bit_count() == 1
    return n == 2*k+1 or (n,k) in ((90,2),(23,3))


def run():
    # Ascending x here, descending complementary divisor in the page.
    rows = {n:count(n,9) for n in range(19,7560) if 7560%(n+1)==0}
    assert len(rows) == 50 and rows[19] == 262144 and rows[27] == 8192524
    assert [n for n, value in rows.items() if value.bit_count()==1] == [19]
    different = [m ^ rows[19] for n,m in rows.items() if n != 19]

    def separates(positions):
        mask = sum(1 << p for p in positions)
        return all(x & mask for x in different)

    assert not any(map(separates, combinations(range(max(rows.values()).bit_length()),2)))
    assert not any(map(separates, combinations(range(19),3)))
    assert [tuple(i+1 for i in t) for t in combinations(range(20),3) if separates(t)] == [(8,11,20),(12,18,20)]
    assert separates([7,10,19]) and separates([2,7,10,14])
    assert [n for n,v in rows.items() if v & ((1<<7)+(1<<10)+(1<<14)) == 0] == [19,27]
    assert json.loads((here/"nine/counts.json").read_bytes()) == [[n,str(v)] for n,v in rows.items()]
    print("PASS all 50 candidate counts and raw-bit controls")
    for n in range(2049):
        for k in range(10):
            m = count(n,k)
            assert (k<n and m.bit_count()==1) == listed(n,k)
    print("PASS all 20,490 pairs for n from 0 through 2048")


if __name__ == "__main__":
    run()
