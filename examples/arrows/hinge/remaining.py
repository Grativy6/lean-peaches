"""Exact constraints on two opposite I masks. Recreate remaining.csv on stdout."""

import sys, csv
from pathlib import Path

sys.path.append(
    str(Path(__file__).resolve().parent.parent / "turn")
)
from frames import H, F, L, groups, adj, lin, det, divide, sub, sc, sq, neg
from gen import ordered
from replay import sgn


def main():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    # Representatives taken in increasing squared length.
    labels = [(7, -4), (6, -3), (3, 0), (2, 1)]
    A, d = adj(F), det(F)
    for size in labels:
        h = next(x for x in H if sq(x) == size)
        assert {divide(lin(lin(h, A), G), d) for G in groups()} == {
            x for x in H if sq(x) == size
        }
    assert set(map(sq, H)) == set(labels)
    assert all(sgn(sub(sc(4, L), size)) > 0 for size in labels)
    shapes = set()
    for u, v in ordered(2):
        k = sum(x * y for x, y in zip(u, v))
        a, b = sorted((sum(u) - k, sum(v) - k))
        shapes.add((a, b, k, 5 - a - b - k))
    assert len(shapes) == 15
    limits = {
        (0, 2, 2): (1, 1),
        (0, 2, 3): (1, 1),
        (0, 3, 2): (9, 4),
        (1, 1, 2): (1, 1),
        (1, 1, 3): (1, 1),
        (1, 2, 1): (3, 2),
        (1, 3, 1): (4, 1),
        (1, 2, 2): (9, 4),
        (2, 2, 0): (4, 1),
        (2, 3, 0): (4, 1),
        (2, 2, 1): (3, 1),
    }
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(
        [
            "positive_only",
            "negative_only",
            "both",
            "neither",
            "h_squared_constant",
            "h_squared_phi",
            "positive_mask",
            "negative_mask",
        ]
    )
    n = 0
    for a, b, k, w in sorted(shapes):
        if (a, b, k) not in limits:
            assert (a, b) == (0, 1) or (a, b, k) == (1, 1, 1)
            if (a, b) == (0, 1):
                assert all(sc(4, s) != L for s in labels)
            continue
        num, den = limits[a, b, k]
        for size in labels:
            if sgn(sub(sc(num, L), sc(den, size))) < 0:
                continue
            n += 1
            out.writerow(
                [
                    a,
                    b,
                    k,
                    w,
                    *size,
                    "abcde"[:a] + "abcde"[a + b : a + b + k],
                    "abcde"[a : a + b + k],
                ]
            )
    assert n == 32


if __name__ == "__main__":
    main()
