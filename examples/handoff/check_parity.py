"""Check all seven erasures against the 165 actual sums of an irregular example.

Run with Python 3. No packages, floating point or network access required.
"""
from itertools import combinations

POINTS = ((0, 0, 0), (2, 0, 0), (0, 3, 0), (3, 1, 4))
PAIRS = tuple(combinations(range(4), 2))
PROBES = (("AC", "BC"), ("AB", "BC"), ("AC", "CD"), ("BD", "CD"),
          ("AB", "AD"), ("BC", "BD"), ("AB", "CD"))
SIGNS = (1, -1, -1, -1, -1, 1, 1)


def position(a):
    # One unmatched A, with p_i^+ = q_i and p_i^- = 0.
    return tuple(POINTS[0][j] + sum(a[i] * POINTS[i][j] for i in range(4))
                 for j in range(3))


def split(label):
    # Park six pairs on A. The two left over go to the named axes.
    return (6 + label.count("A"), *(label.count(c) for c in "BCD"))


def squared(a, b):
    return sum((x - y) ** 2 for x, y in zip(position(a), position(b)))


def recover(received):
    """Only the six surviving squares are available here."""
    missing = received.index(None)
    terms = sum(s * x for s, x in zip(SIGNS, received) if x is not None)
    result = received.copy()
    result[missing] = -SIGNS[missing] * terms
    return result


def predict(a, b, packet):
    w = [x - y for x, y in zip(a, b)]
    return -sum(w[i] * w[j] * x for (i, j), x in zip(PAIRS, packet[:6]))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    allocations = [(a, b, c, 8 - a - b - c) for a in range(9)
                   for b in range(9 - a) for c in range(9 - a - b)]
    assert len(set(map(position, allocations))) == len(allocations) == 165
    reference = [(a, b, squared(a, b)) for a, b in combinations(allocations, 2)]
    assert len(reference) == 13530
    packet = [squared(split(a), split(b)) for a, b in PROBES]
    assert packet == [4, 9, 26, 13, 18, 29, 33]
    for slot, (left, right) in enumerate(PROBES):
        received = packet.copy()
        received[slot] = None
        repaired = recover(received)
        assert repaired == packet
        for a, b, value in reference:
            assert predict(a, b, repaired) == value, (slot, a, b)
        print(f"{left} to {right} restored with squared distance {repaired[slot]}, "
              f"all {len(reference):,} comparisons agree.")


if __name__ == "__main__":
    main()
