"""Find and fix a single unknown error using exact squared readings.

Run beside check_parity.py with Python 3. The decoder receives only the
eight reported squares and the two fixed check rows. It gets no answer key.
"""
from fractions import Fraction
from itertools import combinations

from check_parity import PROBES, predict, squared

LONG = PROBES + (("ABBD", "CCCC"),)
SHORT = (("AD", "BD"), ("AD", "CD"), ("AD", "DD"), ("AA", "BC"),
         ("AA", "BD"), ("AB", "CD"), ("CD", "DD"), ("BC", "DD"))
H = (1, -1, -1, -1, -1, 1, 1, 0)
K = (2, -4, 1, -8, 2, -4, 0, 1)
U = (-3, -3, -3, 1, 1, 1, 1, 0)
V = (-2, 2, -4, -1, 2, 0, -2, 1)


def repair(received, first, second):
    """Assume at most one substitution. Return the index and the fixed squares."""
    r, s = (sum(c * x for c, x in zip(row, received)) for row in (first, second))
    result = list(received)
    if r == s == 0:
        return None, result
    matches = [(i, a, b) for i, (a, b) in enumerate(zip(first, second)) if a*s == b*r]
    if len(matches) != 1:
        raise ValueError("The residuals do not fit a single error.")
    i, a, b = matches[0]
    result[i] -= Fraction(r, a) if a else Fraction(s, b)
    return i, result


def unpack_short(v):
    ab, ac, ad, aa_bc, aa_bd, _, cd, _ = v
    return [ab, ac, ad, 2*ab + 2*ac - aa_bc, 2*ab + 2*ad - aa_bd, cd]


def experiment(budget, probes, first, second, unpack):
    def allocation(label):
        return tuple(label.count(i) + (budget - len(label) if i == "A" else 0)
                     for i in "ABCD")

    allocations = [(a, b, c, budget-a-b-c) for a in range(budget+1)
                   for b in range(budget-a+1) for c in range(budget-a-b+1)]
    direct = [(a, b, squared(a, b)) for a, b in combinations(allocations, 2)]
    truth = [squared(allocation(a), allocation(b)) for a, b in probes]
    assert repair(truth, first, second) == (None, truth)
    trials = 0
    for i, original in enumerate(truth):
        for wrong in (0, original + 12, Fraction(1, 7)):
            assert wrong != original
            received = truth.copy()
            received[i] = wrong
            where, fixed = repair(received, first, second)
            assert where == i and fixed == truth
            table = [int(x) for x in unpack(fixed)]
            assert table == unpack(fixed)
            assert all(predict(a, b, table) == value for a, b, value in direct)
            trials += 1
    print(f"{budget} pairs, {len(allocations)} allocations, {len(direct):,} distances. "
          f"All {trials} errors and the clean control passed.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    riddle = [4, 9, 26, 25, 18, 29, 33, 186]
    where, fixed = repair(riddle, H, K)
    assert where == 3 and fixed == [4, 9, 26, 13, 18, 29, 33, 186]
    print(f"Riddle solved. Slot {where + 1} has true square {fixed[where]}.")
    experiment(8, LONG, H, K, lambda v: v[:6])
    experiment(8, SHORT, U, V, unpack_short)
    experiment(2, SHORT, U, V, unpack_short)


if __name__ == "__main__":
    main()
