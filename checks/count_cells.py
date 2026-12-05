"""Compare the six- and seven-cut rows using exact rational arithmetic."""

from fractions import Fraction as F
from math import ceil, lcm


def mobius(n):
    if n == 1:
        return 1
    return -sum(mobius(d) for d in range(1, n) if n % d == 0)


def balanced(n):
    weights = {d: -mobius(d) for d in range(1, n + 1)}
    weights[n + 1] = (n + 1) * sum((F(mobius(d), d) for d in weights), F())
    return weights


def read(weights, k):
    return sum((v * F(k % d, d) for d, v in weights.items()), F())


def gain_table(before, after):
    period = lcm(*before, *after)
    return [
        (1 - read(before, k)) ** 2 - (1 - read(after, k)) ** 2
        for k in range(period)
    ]


def whole_gain_bounds(table, cells):
    charges = [table[k % len(table)] / (k * (k + 1)) for k in range(1, cells + 1)]
    paid = sum(charges, F())
    return charges, paid + min(table) / (cells + 1), paid + max(table) / (cells + 1)


def seventh_adjustment(six, seven):
    # Independent construction from the balanced Möbius weights; the second
    # adjustment adds (k mod 11 - k mod 10) / 20 to the readout.
    for sign in (1, -1):
        candidate = dict(seven)
        candidate[10] = candidate.get(10, 0) - sign * F(10, 20)
        candidate[11] = candidate.get(11, 0) + sign * F(11, 20)
        assert read(six, 7) == F(16, 15)
        assert all(read(candidate, k) == 1 for k in range(1, 8))
        assert all(read(candidate, k) == read(seven, k) for k in range(1, 10))
        assert read(candidate, 8) == read(candidate, 9) == F(113, 105)
        assert read(seven, 10) == F(8, 105)
        assert read(candidate, 10) == F(8, 105) + sign * F(1, 2)
        assert (F(8, 105) - read(candidate, 10)) / 10 == -sign * F(1, 20)
        table = gain_table(six, candidate)
        assert len(table) == 9240
        charges, low, high = whole_gain_bounds(table, 768)
        if sign == 1:
            units = sum(10_000_000 * charge // 1 for charge in charges)
            assert units == 50_744 and min(table) >= -3
            assert F(units, 10_000_000) - F(3, 769) > F(1, 1000)
            print(f"Signed rounded count: {units} ten-millionths across 768 cells.")
        else:
            assert high < -F(1, 1000)
        direction = "correcting" if sign == 1 else "opposite"
        print(
            f"Seven exact, {direction} adjustment: address 10 reads {read(candidate, 10)}. "
            f"Whole gain vs. the six-cut row in millionths: "
            f"[{low * 10**6 // 1}, {ceil(high * 10**6)}]."
        )


def main():
    a, b = balanced(6), balanced(7)
    # Label 1 always reads zero; the six nonzero sensors are those in the Lean row.
    w = {k: 2 * a.get(k, 0) - b.get(k, 0) for k in set(a) | set(b) if k != 1}
    gain = gain_table(a, w)
    period = len(gain)
    assert all(read(w, k) == 2 * read(a, k) - read(b, k) for k in range(period))
    assert period == 840 and min(gain) == F(-795, 11025)
    _, lo, hi = whole_gain_bounds(gain, 128)
    assert lo > F(1, 10000)
    window = max(6, ceil((1 + sum(abs(v) for v in w.values())) ** 2))
    bill = sum(
        ((1 - read(w, k)) ** 2 / (k * (k + 1)) for k in range(1, window + 1)), F()
    )
    assert all(read(w, k) == 1 for k in range(1, 7)) and window == 36 and 0 <= bill < 1
    print(
        f"Period {period}; 128-cell enclosure for the whole gain in millionths: "
        f"[{lo * 10**6 // 1}, {-(-hi * 10**6 // 1)}]."
    )
    print(f"The finite witness fits 1 through 6. Its {window}-cell bill is {bill}.")
    seventh_adjustment(a, b)


if __name__ == "__main__":
    main()
