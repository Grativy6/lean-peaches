"""Charge a dyadic midpoint on its own window, with rational outward error bounds."""
import argparse
from fractions import Fraction
from math import ceil, floor
import json
from pathlib import Path

from moving_pair import mobius_sieve

Q = 1 << 64                 # scale for enclosing the last Möbius coefficient
UNITS = 10**15              # bill units
SWEEP = (*range(1, 257), 512, 1024, 2048, 4096)


def balanced_weights(h, mu):
    slope = sum((Fraction(mu[d], d) for d in range(1, h + 1)), Fraction())
    weights = {d: -mu[d] for d in range(2, h + 1) if mu[d]}
    weights[h + 1] = (h + 1) * slope
    return weights


def window(h, weights):
    amplitude = 1 + sum(map(abs, weights.values()))
    return max(h, ceil(amplitude**2))


def charge_units(lo, hi, denominator):
    smallest = max(lo, -hi, 0)
    largest = max(abs(lo), abs(hi))
    return UNITS*smallest**2 // denominator, -(-UNITS*largest**2 // denominator)


def add(bounds, lo_hi):
    bounds[0] += lo_hi[0]
    bounds[1] += lo_hi[1]


def difference(left, right):
    return [left[0]-right[1], left[1]-right[0]]


def price(h, mu=None):
    if h < 1:
        raise ValueError("the cutoff must be positive")
    if mu is None:
        mu = mobius_sieve(2*h)
    old = balanced_weights(h, mu)
    later = balanced_weights(2*h, mu)
    mixed = {d: Fraction(old.get(d, 0) + later.get(d, 0), 2) for d in old.keys() | later.keys()}
    w0, w1 = window(h, old), window(h, mixed)
    assert w0 <= w1
    tail0 = old[h+1] * Q
    tail2 = later[2*h+1] * Q
    lo0, hi0 = floor(tail0), ceil(tail0)
    lo2, hi2 = floor(tail2), ceil(tail2)
    original = [0, 0]
    retained = [0, 0]
    added = [0, 0]
    band = [0, 0]
    low_count = high_count = 0
    # Each running count is the first difference of the corresponding Möbius floor sum.
    # Chunking keeps storage independent of the potentially much larger new window.
    for start in range(1, w1 + 1, 65536):
        stop = min(w1, start + 65535)
        low = [0] * (stop-start+1)
        high = [0] * len(low)
        for d in range(1, 2*h + 1):
            if mu[d]:
                jumps = low if d <= h else high
                for k in range(((start+d-1)//d)*d, stop+1, d):
                    jumps[k-start] += mu[d]
        for index, (j0, j2) in enumerate(zip(low, high)):
            k = start + index
            low_count += j0
            high_count += j2
            m0, m2 = k // (h+1), k // (2*h+1)
            floor0 = (1-low_count)*Q
            floor2 = (1-low_count-high_count)*Q
            e0lo, e0hi = floor0 + lo0*m0, floor0 + hi0*m0
            e2lo, e2hi = floor2 + lo2*m2, floor2 + hi2*m2
            if k <= 2*h:
                assert e2lo <= 0 <= e2hi
                e2lo = e2hi = 0
            if k <= h:
                assert e0lo <= 0 <= e0hi
                continue
            denom = Q*Q*k*(k+1)
            if k <= w0:
                cell = charge_units(e0lo, e0hi, denom)
                add(original, cell)
                if k <= 2*h:
                    add(band, cell)
            add(retained if k <= w0 else added,
                charge_units(e0lo+e2lo, e0hi+e2hi, 4*denom))
    full = [retained[0]+added[0], retained[1]+added[1]]
    saved = difference(original, retained)
    net = difference(saved, added)
    status = ("same_window" if w0 == w1 else "paid" if net[0] > 0
              else "loss" if net[1] < 0 else "undecided")
    return {"cutoff":h, "old_window":w0, "new_window":w1, "added_cells":w1-w0,
            "bill_scale":UNITS, "old_bill":original, "midpoint_on_old":retained,
            "old_charge_through_double_cutoff":band, "old_saving":saved, "extra_charge":added,
            "net_saving":net, "new_bill":full, "status":status,
            "old_square_pass":original[1]**2 <= (h+1)*UNITS**2,
            "new_square_pass":full[1]**2 <= (h+1)*UNITS**2,
            "whole_square_via_tail":(full[1]+UNITS)**2 <= (h+1)*UNITS**2,
            "old_whole_square_via_tail":(original[1]+UNITS)**2 <= (h+1)*UNITS**2}


def sweep():
    mu = mobius_sieve(2*max(SWEEP))
    return {"definition":"(base H + base (2H)) / 2 on shared labels", "slope_scale":Q,
            "bill_scale":UNITS, "cutoffs":list(SWEEP), "rows":[price(h,mu) for h in SWEEP]}


def display(row):
    def interval(field):
        lo, hi = row[field]
        # Round both displayed endpoints outwards to nine decimal places.
        unit = UNITS // 10**9
        def decimal(value):
            whole, part = divmod(abs(value),10**9)
            return f"{'-' if value < 0 else ''}{whole}.{part:09d}"
        return f"[{decimal(lo//unit)}, {decimal(-(-hi//unit))}]"
    print(f"Midpoint at cutoff {row['cutoff']}, window {row['old_window']} to {row['new_window']}.")
    for label, field in [("Old bill","old_bill"),("Old-cell saving","old_saving"),
                         ("Extra-cell charge","extra_charge"),("Net saving","net_saving"),
                         ("New bill","new_bill")]:
        print(f"{label}: {interval(field)}")
    print(f"Expansion: {row['status']}. Square budget H+1: {row['cutoff']+1}. "
          f"Certified before: {row['old_square_pass']}. Certified after: {row['new_square_pass']}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("cutoff", type=int, nargs="?")
    group.add_argument("--sweep", action="store_true")
    parser.add_argument("--output",type=Path)
    parser.add_argument("--json",action="store_true",help="print the exact integer enclosures")
    args = parser.parse_args()
    if args.cutoff is not None and args.cutoff < 1:
        parser.error("the cutoff must be positive")
    result = sweep() if args.sweep else price(args.cutoff)
    if args.output:
        args.output.write_text(json.dumps(result,separators=(",", ":")) + "\n")
    elif args.json:
        print(json.dumps(result,separators=(",", ":")))
    elif args.sweep:
        rows = result["rows"]
        print(f"Net gain on a strictly larger window at {sum(r['status']=='paid' for r in rows)} of {len(rows)} cutoffs.")
    else:
        display(result)


if __name__ == "__main__":
    main()
