"""Independently price the sixth backwards move with exact rational arithmetic."""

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


def main():
    a, b = balanced(6), balanced(7)
    # Label 1 always reads zero; the six nonzero sensors are those in the Lean row.
    w = {k: 2 * a.get(k, 0) - b.get(k, 0) for k in set(a) | set(b) if k != 1}
    read = lambda r, k: sum((v * F(k % d, d) for d, v in r.items()), F())
    period = lcm(*a, *b)
    gain = []
    for k in range(period):
        before, after = read(a, k), read(w, k)
        assert after == 2 * before - read(b, k)
        gain.append((1 - before) ** 2 - (1 - after) ** 2)
    assert period == 840 and min(gain) == F(-795, 11025)
    prefix = sum((gain[k % period] / (k * (k + 1)) for k in range(1, 129)), F())
    lo, hi = prefix + min(gain) / 129, prefix + max(gain) / 129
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


if __name__ == "__main__":
    main()
