"""Verify a complete scan and count the two properties separately."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys


def verify(lines):
    counts = Counter()
    examples = {}
    if len(lines) != 29999:
        raise ValueError("Expected rows 2 through 30000")
    for n, line in enumerate(lines, 2):
        row, spare, size, history = line.split()
        prices = list(map(int, history.split(",")))
        if int(row) != n or spare not in {"0", "1"}:
            raise ValueError(f"Missing, out-of-order or unexpected result for row {n}")
        if prices[0] != 1 or prices[-1] != int(size) or prices != sorted(prices):
            raise ValueError(f"Bad price history at row {n}")
        key = int(spare), int(len(prices) != len(set(prices)))
        counts[key] += 1
        examples.setdefault(key, n)
    return counts, examples


if __name__ == "__main__":
    data = Path(sys.argv[1]).read_text(encoding="ascii").splitlines()
    totals, first = verify(data)
    for (spare, flat), count in sorted(totals.items()):
        print(f"Spare {spare}, flat step {flat}, rows {count}, first {first[spare,flat]}")
    digest = sha256(("\n".join(data)+"\n").encode("ascii")).hexdigest()
    if digest != "4cba1d30981f6872ff91c15ef98914c77415d26d51eeb50eafd22d1b1327b69a":
        raise SystemExit("This table differs from the recorded run. Compare the affected rows.")
    print("All rows match the recorded table.")
