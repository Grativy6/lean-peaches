"""Exact checks for the four-axis mixed erasure/error theorem.

Run with Python 3 alongside check_parity.py. Inputs to the finite decoder
are squared readings (None for a marked erasure) and the labelled rows.
All comparisons use integer or rational arithmetic.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd

from check_parity import PROBES, predict, squared

# The first seven retain their two-letter comparisons. Slot 8 is from the
# Porch, slot 9 from Dust. Spare pairs go on A on both sides of a probe.
LABELS = PROBES + (("ABBD", "CCCC"), ("ABBBBBBB", "CCCDDDDD"))
EXTRA = (
    (4, -1, -2, -1), (2, -4, 3, -1), (2, -1, -4, 3), (3, 2, -1, -4),
    (4, -3, -3, 2), (5, 2, -6, -1), (5, -6, -1, 2), (3, -1, -7, 5),
    (3, 5, -2, -6), (7, -5, 1, -3), (2, 1, 5, -8),
)


def park(a, budget):
    free = budget - sum(a)
    assert min(a) >= 0 and free >= 0
    return (a[0] + free, *a[1:])


def twenty():
    for left, right in LABELS:
        yield tuple(park(tuple(label.count(i) for i in "ABCD"), 8)
                    for label in (left, right))
    for w in EXTRA:
        assert sum(w) == 0
        yield (park(tuple(max(0, v) for v in w), 8),
               park(tuple(max(0, -v) for v in w), 8))


def cubic(n):
    budget = 1 + n + n**3
    for u in range(1, n + 1):
        yield (1, u, u**3, budget - 1 - u - u**3), (0, 0, 0, budget)


def row(a, b):
    w = [u-v for u, v in zip(a, b)]
    assert len(w) == 4 and sum(w) == 0
    return tuple(-u*v for u, v in combinations(w, 2))


def dot(r, x):
    return sum(a*b for a, b in zip(r, x))


def det(matrix):
    """Bareiss elimination with row swaps and exact divisions."""
    m = [list(r) for r in matrix]
    n = len(m)
    previous = sign = 1
    for k in range(n-1):
        if not m[k][k]:
            pivot = next((i for i in range(k+1, n) if m[i][k]), None)
            if pivot is None:
                return 0
            m[k], m[pivot] = m[pivot], m[k]
            sign = -sign
        pivot = m[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                value = pivot*m[i][j] - m[i][k]*m[k][j]
                m[i][j], rem = divmod(value, previous)
                assert rem == 0
        previous = pivot
    return sign*m[-1][-1]


def recover(rows, received, t):
    """Try six present slots, then score against all present slots."""
    present = [i for i, v in enumerate(received) if v is not None]
    assert len(present) >= 6 + 2*t
    for selected in combinations(present, 6):
        matrix = [rows[i] for i in selected]
        denom = det(matrix)
        if not denom:
            continue
        numerators = []
        for j in range(6):
            m = [list(r) for r in matrix]
            for k, i in enumerate(selected):
                m[k][j] = received[i]
            numerators.append(det(m))
        wrong = set()
        for i in present:
            if dot(rows[i], numerators) != denom * received[i]:
                wrong.add(i)
                if len(wrong) > t:
                    break
        else:
            return [Fraction(v, denom) for v in numerators], wrong
    raise ValueError("No consistent six-row fit.")


def audit(probes, budget, lost, lies):
    rows = [row(a, b) for a, b in probes]
    n = len(rows)
    assert n == 6 + len(lost) + 2*len(lies) and lost.isdisjoint(lies)
    assert all(sum(a) == sum(b) == budget and min(*a, *b) >= 0 for a, b in probes)
    squares = [squared(a, b) for a, b in probes]
    if budget == 8:
        assert squares[:9] == [4, 9, 26, 13, 18, 29, 33, 186, 597]
    minimum = min(abs(det(m)) for m in combinations(rows, 6))
    assert minimum > 0
    print(f"{n} readings, {budget} pairs. All {comb(n,6):,} minors are nonzero. "
          f"Smallest absolute determinant {minimum}.")
    received = [None if i in lost else x + lies.get(i, 0)
                for i, x in enumerate(squares, 1)]
    table, wrong = recover(rows, received, len(lies))
    assert {i+1 for i in wrong} == set(lies)
    assert [dot(r, table) for r in rows] == squares
    assert table == [4, 9, 26, 13, 18, 29]
    print(f"Erased {sorted(lost)}, located {sorted(i+1 for i in wrong)}.")
    # The decoded table also answers questions at other budgets.
    pts = [(a,b,c,8-a-b-c) for a in range(9)
           for b in range(9-a) for c in range(9-a-b)]
    assert len(pts) == 165
    assert all(predict(a, b, table) == squared(a, b) for a, b in combinations(pts, 2))
    print("All 13,530 direct squared distances agree.")


def count_directions():
    # Sign and common factors do not affect the direction of the row.
    directions = set()
    for a, b, c in product(range(-8, 9), repeat=3):
        w = (a,b,c,-a-b-c)
        if 0 < sum(abs(v) for v in w) <= 16:
            g = gcd(*w)
            v = tuple(x//g for x in w)
            directions.add(max(v, tuple(-x for x in v)))
    assert len(directions) == 841
    slopes = set()
    for a, b, _, _ in directions:
        if a or b:
            g = gcd(a, b)
            slopes.add(max((a//g, b//g), (-a//g, -b//g)))
    assert len(slopes) == 66
    print("Eight pairs allow 841 primitive directions and 66 slopes on A and B.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    count_directions()
    audit(list(twenty()), 8, {2,6,13,17}, {3: 1, 7: -4, 8: 411, 9: -411, 15: 2})
    audit(list(cubic(11)), 1+11+11**3, {1}, {4: 10, 8: -4})
