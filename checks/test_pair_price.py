"""Check the optional pair reader against literal remainders and rational cell widths."""
from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def period_mean(a, b):
    period = lcm(a, b)
    return Q(sum((k % a - k % b) ** 2 for k in range(period)), period)


def query(*args):
    return subprocess.run(
        ["lake", "env", "lean", "--run", "clients/PairPrice.lean", *map(str, args)],
        cwd=ROOT, capture_output=True, text=True, timeout=90,
    )


def check_quote(a, b, start, expected):
    result = query(a, b, start)
    result.check_returncode()
    quote = json.loads(result.stdout)
    period = lcm(a, b)
    assert quote["labels"] == [str(a), str(b)] and int(quote["tail_from"]) == start
    assert int(quote["period"]) == period and Q(quote["mean_square"]) == expected
    assert quote["mean_theorem"] == "CleanPeaches.ResiduePairMoment.period_sum"
    assert quote["tail_theorem"] == "CleanPeaches.ResiduePairMoment.weighted_tail"
    center = expected / start
    radius = period * expected / (start * (start + 1))
    assert Q(quote["tail_center"]) == center and Q(quote["tail_radius"]) == radius
    assert Q(quote["tail_lower"]) == max(0, center - radius)
    assert Q(quote["tail_upper"]) == center + radius
    return quote


def main():
    for a in range(1, 25):
        for b in range(1, 25):
            algebra = Q(2*a*a + 2*b*b - 3*a*b - gcd(a, b)**2, 6)
            assert period_mean(a, b) == algebra
    print("576 literal period means agree.", flush=True)
    check_quote(6, 4, 49, period_mean(6, 4))
    check_quote(7, 7, 1, Q(0))
    check_quote(10, 11, 11000, Q(37, 2))
    # Consecutive labels have period q(q+1). This control would be infeasible by enumeration.
    q = 10**9
    check_quote(q, q+1, q*(q+1), Q(q*(q+1)+1, 6))
    # An independent infinite-tail bracket uses literal cells, then the largest
    # possible squared difference (4) times the remaining width (1/stop).
    a, b, start, stop = 2, 3, 61, 6000
    quote = check_quote(a, b, start, period_mean(a, b))
    paid = sum(Q((k % a - k % b)**2, k*(k+1)) for k in range(start, stop))
    assert Q(quote["tail_lower"]) <= paid
    assert paid + Q(4, stop) <= Q(quote["tail_upper"])
    for args in [(0, 3, 1), (2, 3, 0)]:
        failure = query(*args)
        assert failure.returncode == 2 and "positive integers" in failure.stderr
    print("Five reader results, two invalid requests, and the independent tail bracket passed.")


if __name__ == "__main__":
    main()
