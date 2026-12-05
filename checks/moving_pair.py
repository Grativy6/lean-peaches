"""Certify the squared finite bill for the moving half-step on a declared set of cutoffs.

Run python3 checks/moving_pair.py. Use --json for the per-cutoff integer certificates.
Lower and upper endpoints have denominator SCALE. A straddling interval is inconclusive.
"""

import argparse
from array import array
from fractions import Fraction
import json
from math import ceil, floor, isqrt, lcm

from count_cells import balanced, read


SCALE = 10**12


def mobius_sieve(n):
    mu = [1] * (n + 1)
    prime = [True] * (n + 1)
    for p in range(2, n + 1):
        if not prime[p]:
            continue
        for j in range(p, n + 1, p):
            mu[j] = -mu[j]
            prime[j] = False
        for j in range(p * p, n + 1, p * p):
            mu[j] = 0
    return mu


def units(total, cells):
    # Summing directed floors gives a rigorous lower bound for any signed sum.
    return [total, total + cells]


def square_status(interval, h):
    lo, hi = interval
    # Every bill is a sum of nonnegative charges, including the smaller-turn estimate.
    lo = max(0, lo)
    assert lo <= hi
    if hi**2 <= (h + 1) * SCALE**2:
        return "pass"
    if lo**2 > (h + 1) * SCALE**2:
        return "fail"
    return "undecided"


def smaller_turn(amplitude, width, full_mass, cross4, bend, original, h):
    """Price a dyadic fraction of a full turn inside the original window.

    cross4 encloses four times the residual/half-step correlation, bend its
    squared cost. Both intervals are in integer units of 1/SCALE.
    """
    if cross4[0] > 0:
        direction, signed_low = 1, cross4[0]
    elif cross4[1] < 0:
        direction, signed_low = -1, -cross4[1]
    else:
        return None
    spare = width - amplitude**2
    if spare <= 0 or bend[1] <= 0:
        return None
    # With a fraction u of the full step, the squared amplitude increases by
    # u*full_mass*(2*amplitude + u*full_mass).
    limit = min(1, spare / (full_mass * (2*amplitude + full_mass)),
                Fraction(signed_low, 4*bend[1]))
    divisor = 1
    while Fraction(1, divisor) > limit:
        divisor *= 2
    u = Fraction(direction, divisor)
    assert max(h, ceil((amplitude + abs(u)*full_mass)**2)) == width
    linear = sorted((-u * bound / 2 for bound in cross4))
    change = [linear[0] + u*u*bend[0], linear[1] + u*u*bend[1]]
    assert change[1] < 0
    bounds = [floor(original[0] + change[0]), ceil(original[1] + change[1])]
    return {"fraction_of_plus_half": str(u), "bill": bounds}


def direct_control(h, half, window, record):
    # A different construction reads the residue weights themselves and sums exact fractions.
    base = balanced(h)
    del base[1]  # the label 1 reads zero but its weight would still affect the window
    q = h + 3
    exact = {}
    settings = [("base", 0), ("plus", half), ("minus", -half),
                ("policy", half * Fraction(record["fraction_of_plus_half"]))]
    for name, amount in settings:
        weights = base.copy()
        weights[q] = amount * q
        weights[q + 1] = -amount * (q + 1)
        bound = max(h, ceil((1 + sum(map(abs, weights.values()))) ** 2))
        if name == "policy":
            assert bound == record["policy_window"]
        else:
            assert bound == (record["base_window"] if name == "base" else window)
        assert all(read(weights, k) == 1 for k in range(1, h + 1))
        bill = sum(((1 - read(weights, k))**2 / (k * (k + 1))
                    for k in range(1, bound + 1)), Fraction())
        lo, hi = record["intervals"][name]
        assert lo <= SCALE * bill <= hi
        assert square_status([lo, hi], h) == ("pass" if bill**2 <= h + 1 else "fail")
        exact[name] = bill
    sign = "plus" if exact["plus"] <= exact["minus"] else "minus"
    assert sign == record["choice"] and exact["policy"] <= exact["base"]
    cap = record["any_amount_saving_at_most_units"]
    if cap is not None:
        assert all(SCALE * (exact["base"] - bill) <= cap for bill in exact.values())


def price(h, mu, tail_weight):
    q = h + 3
    half = Fraction(1, 2 * q)
    amplitude = 1 + sum(abs(m) for m in mu[2:h + 1]) + abs(tail_weight)
    base_window = max(h, ceil(amplitude**2))
    window = max(h, ceil((amplitude + half * (2 * q + 1))**2))
    # This is the first difference of sum_d mu(d)*floor(k/d).
    jumps = [0] * (window + 1)
    for d in range(1, h + 1):
        if mu[d]:
            for k in range(d, window + 1, d):
                jumps[k] += mu[d]
    common = lcm(tail_weight.denominator, 2 * q)
    tail = tail_weight.numerator * (common // tail_weight.denominator)
    step = common // (2 * q)
    denom_sq = common * common
    running = base = plus = minus = signed = 0
    short_cross = short_bend = 0
    for k in range(1, window + 1):
        running += jumps[k]
        residual = (1 - running) * common + tail * (k // (h + 1))
        delta = (k % q - k % (q + 1)) * step
        if k <= h:
            assert residual == delta == 0
        if k == q:
            assert 2 * delta == -common
        divisor = denom_sq * k * (k + 1)
        if k <= base_window:
            base += SCALE * residual**2 // divisor
            short_cross += SCALE * (4 * residual * delta) // divisor
            short_bend += SCALE * delta**2 // divisor
        plus += SCALE * (residual - delta)**2 // divisor
        minus += SCALE * (residual + delta)**2 // divisor
        signed += SCALE * (4 * residual * delta) // divisor
    # Zero prefix charges are exact, so only later cells contribute rounding uncertainty.
    intervals = {"base": units(base, base_window - h),
                 "plus": units(plus, window - h), "minus": units(minus, window - h)}
    cross = units(signed, max(0, window - q + 1))
    if cross[0] >= 0:
        choice = "plus"
    elif cross[1] < 0:
        choice = "minus"
    else:
        choice = "undecided"
    # Spend the full turn only if its certified bill beats the original.
    # Otherwise use the largest dyadic fraction within both certified margins.
    short_count = max(0, base_window - q + 1)
    cross4 = units(short_cross, short_count)
    bend = units(short_bend, short_count)
    gain_cap = None
    if bend[0] > 0:
        gain_cap = ceil(Fraction(max(abs(x) for x in cross4)**2, 16*bend[0]))
    if choice != "undecided" and intervals[choice][1] < intervals["base"][0]:
        setting, policy, w = "full", Fraction(1 if choice == "plus" else -1), window
        intervals["policy"] = intervals[choice]
    else:
        trim = smaller_turn(amplitude, base_window, half * (2*q + 1),
                            cross4, bend, intervals["base"], h)
        if trim is not None:
            setting, policy, w = "smaller", Fraction(trim["fraction_of_plus_half"]), base_window
            intervals["policy"] = trim["bill"]
        else:
            setting, policy, w = "zero", Fraction(0), base_window
            intervals["policy"] = intervals["base"]
    rec = {"cutoff": h, "first_label": q, "base_window": base_window, "window": window,
           "intervals": intervals, "minus_bill_minus_plus_bill": cross, "choice": choice,
           "setting": setting, "fraction_of_plus_half": str(policy), "policy_window": w,
           "base_cross_times_four": cross4, "base_curvature": bend,
           "any_amount_saving_at_most_units": gain_cap,
           "square_status": {name: square_status(bounds, h) for name, bounds in intervals.items()}}
    if h <= 10:
        direct_control(h, half, window, rec)
    return rec


def short_head(h):
    """Use complementary divisors and a uniform tail bound, without a full-window sweep."""
    # Enumerate mu independently by smallest prime factor. Each composite is
    # generated once, including square factors for which mu stays zero.
    stop = 2*h*(isqrt(h-1)+1)
    mu = array("b", [0]) * (stop+1)
    mu[1] = 1
    primes = array("I")
    composite = bytearray(stop+1)
    for k in range(2, stop+1):
        if not composite[k]:
            primes.append(k)
            mu[k] = -1
        for p in primes:
            j = k*p
            if j > stop:
                break
            composite[j] = 1
            if k % p == 0:
                break
            mu[j] = -mu[k]
    # Full divisor inversion gives sum_{d<=k} mu(d)*floor(k/d)=1. Counting
    # the omitted d>h directly gives 1 minus the floor sum in floor_reading.
    jumps = array("i", [0]) * (stop+1)
    for d in range(h+1, stop+1):
        if mu[d]:
            for k in range(d, stop+1, d):
                jumps[k] += mu[d]
    precision = 2**48
    tail_lo = (h+1)*sum(precision*mu[d] // d for d in range(1, h+1))
    tail_hi = -(h+1)*sum(-precision*mu[d] // d for d in range(1, h+1))
    missing = low = high = 0
    probes = {h+1, h+3, 2*h, stop//2, stop}
    for k in range(h+1, stop+1):
        missing += jumps[k]
        if k in probes:
            assert missing + sum(mu[d]*(k//d) for d in range(1, h+1)) == 1
        m = k//(h+1)
        left = missing*precision + tail_lo*m
        right = missing*precision + tail_hi*m
        least = max(0, left, -right)
        greatest = max(abs(left), abs(right))
        denom = precision**2*k*(k+1)
        low += SCALE*least**2 // denom
        high -= (-SCALE*greatest**2) // denom
    upper = Fraction(high, SCALE) + Fraction(h*h, stop+1) + 1
    # At small h, compare the entire counted baseline head to literal residue weights.
    if h <= 10:
        b = balanced(h)
        exact = sum(((1-read(b, k))**2/(k*(k+1)) for k in range(1, stop+1)), Fraction())
        assert low <= SCALE*exact <= high
    return {"cutoff": h, "head_cells": stop, "baseline_head_units": [low, high],
            "tail_weight_bounds_scaled": [tail_lo, tail_hi], "tail_weight_scale": precision,
            "remaining_energy_cap": str(Fraction(h*h, stop+1)),
            "all_turns_bill_upper_units": ceil(SCALE*upper),
            "all_turns_pass_square": upper**2 <= h+1}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=256)
    parser.add_argument("--also", type=int, nargs="*", default=[512, 1024])
    parser.add_argument("--head", type=int, nargs="*", default=[7, 1024, 16384])
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    if args.through < 1 or any(h < 1 for h in [*args.also, *args.head]):
        parser.error("cutoffs must be positive")
    cutoffs = set(range(1, args.through + 1)).union(args.also)
    mu = mobius_sieve(max(cutoffs))
    slope = Fraction()
    records = []
    for h in range(1, max(cutoffs) + 1):
        slope += Fraction(mu[h], h)
        if h in cutoffs:
            records.append(price(h, mu, (h + 1) * slope))
    result = {"scale": SCALE, "through": args.through, "additional": sorted(cutoffs - set(range(1, args.through+1))),
              "cutoffs": records, "short_heads": [short_head(h) for h in sorted(set(args.head))]}
    if args.json:
        print(json.dumps(result, separators=(",", ":")))
    else:
        print(f"{len(records)} cutoffs, 1 through {args.through}; additional {result['additional']}.")
        for name in ("base", "plus", "minus", "policy"):
            print(name, {s: sum(r["square_status"][name] == s for r in records)
                         for s in ("pass", "fail", "undecided")})
        print("Cheapest direction:", {s: sum(r["choice"] == s for r in records)
                                      for s in ("plus", "minus", "undecided")})
        print("Accepted setting:", {s: sum(r["setting"] == s for r in records)
                                    for s in ("full", "smaller", "zero")})
        for h in sorted({1, 7, args.through, *args.also} & cutoffs):
            r = next(row for row in records if row["cutoff"] == h)
            print(h, r["choice"], r["window"], r["intervals"])
        for check in result["short_heads"]:
            print("All turns:", check)


if __name__ == "__main__":
    main()
