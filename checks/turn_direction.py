"""Choose between two opposite RH worksheet moves using certified interval arithmetic."""
import argparse
from fractions import Fraction as Q
from math import ceil, gcd, lcm
import json

from moving_pair import mobius_sieve

SCALE = 10**15


def pair_mean(a, b):
    return Q(2*a*a + 2*b*b - 3*a*b - gcd(a, b)**2, 6)


def anchor_mean(d):
    return Q(2*d*d - 9*d + 13, 6)


def forecast(q, coefficients):
    """The signed mean and its absolute error coefficient from Turn.price."""
    b = q + 1
    total = sum(coefficients.values(), Q())
    center = total * (anchor_mean(b) - anchor_mean(q))
    spread = abs(total) * (b*anchor_mean(b) + q*anchor_mean(q))
    for d, c in coefficients.items():
        left, right = pair_mean(d, q), pair_mean(d, b)
        center += c * (left-right)
        spread += abs(c) * (lcm(d, q)*left + lcm(d, b)*right)
    return center/2, spread/2


def call_from_bounds(bounds, head):
    lo, hi = bounds
    if lo > 0:
        sign = "positive"
    elif hi < 0:
        sign = "negative"
    elif lo == hi == 0:
        sign = "zero"
    else:
        sign = "undecided"
    return {"sign": sign, "lower": str(lo), "upper": str(hi), "cells_read": head}


def remainder(mean, spread, first):
    center = mean/first
    radius = spread/(first*(first+1))
    return center-radius, center+radius


def certify_descent(h, q, amplitude, window, verdict):
    """A signed dyadic step buys a strict saving inside the old billing window."""
    slack = window-amplitude**2
    if slack <= 0:
        return {"status": "no_ceiling_slack"}
    if verdict["sign"] not in ("positive", "negative"):
        return {"status": "direction_undecided"}
    sign = 1 if verdict["sign"] == "positive" else -1
    correlation = min(abs(Q(verdict[k])) for k in ("lower", "upper"))
    # |p| ≤ q from address q onwards, hence curvature ≤ q by telescoping.
    limit = min(correlation/q, 1/Q(2*q+1), slack/((2*q+1)*(2*amplitude+1)))
    step = Q(1, 2*q)
    while step > limit:
        step /= 2
    new_window = max(h, ceil((amplitude+(2*q+1)*step)**2))
    assert new_window == window
    return {"status": "strict_same_window", "coefficient": str(sign*step),
            "saving_at_least": str(step*correlation), "window": window}


def assess(h, max_cells, target="both"):
    if h < 1 or max_cells < 0:
        raise ValueError("a positive cutoff and a nonnegative cell limit are required")
    if target not in ("both", "finite", "whole", "descent"):
        raise ValueError("unknown target")
    q = h+3
    mu = mobius_sieve(h)
    slope = sum((Q(mu[d], d) for d in range(1, h+1)), Q())
    coeff = {d: -Q(mu[d], d) for d in range(2, h+1) if mu[d]}
    coeff[h+1] = slope
    assert sum(coeff.values(), Q()) == 1
    mean, spread = forecast(q, coeff)
    tail_weight = (h+1)*slope
    den = tail_weight.denominator
    amplitude = 1 + sum(abs(c)*d for d,c in coeff.items())
    old = max(h, ceil(amplitude**2))
    full = max(h, ceil((amplitude+Q(2*q+1,2*q))**2))
    questions = {"base_cross": old, "opposite_turns": full, "whole_turns": None}
    one_question = {"finite": "opposite_turns", "whole": "whole_turns", "descent": "base_cross"}
    windows = questions if target == "both" else {one_question[target]:questions[one_question[target]]}
    results = {}
    finished = set()
    paid = loss = running = visited = 0

    def inspect(name, window):
        lo, hi = Q(paid, SCALE), Q(paid+loss, SCALE)
        if window != visited:
            low_tail, high_tail = remainder(mean, spread, visited+1)
            if window is not None:
                low_end, high_end = remainder(mean, spread, window+1)
                low_tail, high_tail = low_tail-high_end, high_tail-low_end
            lo, hi = lo+low_tail, hi+high_tail
        verdict = call_from_bounds((lo,hi),visited)
        results[name] = verdict
        if verdict["sign"] != "undecided" or window == visited:
            finished.add(name)

    # Include both real window endpoints. Never advance past an undecided finite window.
    stops = {0, max_cells}
    stops.update(window for window in windows.values() if window is not None)
    stops.update(1 << i for i in range(max_cells.bit_length()))
    for stop in sorted(x for x in stops if x <= max_cells):
        start = visited+1
        jumps = [0] * (stop-visited)
        for d in range(1,h+1):
            if mu[d]:
                for k in range(((start+d-1)//d)*d, stop+1, d):
                    jumps[k-start] += mu[d]
        for k in range(start,stop+1):
            running += jumps[k-start]
            residual = (1-running)*den + tail_weight.numerator*(k//(h+1))
            numerator = residual*(k%q-k%(q+1))*SCALE
            if numerator:
                value, rem = divmod(numerator, den*k*(k+1))
                paid += value
                loss += bool(rem)
        visited = stop
        for name, window in windows.items():
            if name not in finished:
                inspect(name, window)
        if len(finished) == len(windows):
            break
    for name in ("opposite_turns", "whole_turns"):
        if name in results:
            results[name]["cheaper"] = {"positive":"plus","negative":"minus","zero":"tie",
                                        "undecided":None}[results[name]["sign"]]
    if "base_cross" in results:
        results["descent"] = certify_descent(h,q,amplitude,old,results["base_cross"])
    return {"cutoff":h, "labels":[q,q+1], "half_step":str(Q(1,2*q)), "scale":SCALE,
            "unweighted_period_mean":str(mean), "tail_error_coefficient":str(spread),
            "base_window":old, "comparison_window":full, "max_cells":max_cells,
            "visited":visited, **results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoff",type=int)
    parser.add_argument("--max-cells",type=int,default=32768)
    parser.add_argument("--target",choices=("both","finite","whole","descent"),default="both",
                        help="stop when the requested comparison or descent direction is certified")
    parser.add_argument("--json",action="store_true")
    parser.add_argument("--existence-only",action="store_true",
                        help="read the universal theorem without constructing the row or choosing its sign")
    args = parser.parse_args()
    if args.cutoff < 1 or args.max_cells < 0:
        parser.error("the cutoff must be positive and the cell limit nonnegative")
    if args.existence_only:
        report = {"cutoff": str(args.cutoff), "strict_descent": True,
                  "arbitrarily_small_same_window": args.cutoff >= 2,
                  "direction": None, "cells_read": 0,
                  "theorem": "CleanPeaches.PrimeTurn.every_cutoff" if args.cutoff >= 2
                             else "CleanPeaches.PrimeTurn.every_positive"}
        if args.json:
            print(json.dumps(report,sort_keys=True))
        else:
            scope = ("in the same window at any prescribed positive radius" if args.cutoff >= 2
                     else "with a larger window")
            print(f"A strict improvement exists {scope}. Direction unevaluated. Zero cells read.")
        return
    report = assess(args.cutoff,args.max_cells,args.target)
    if args.json:
        print(json.dumps(report,sort_keys=True))
        return
    print(f"Cutoff {args.cutoff}, labels {report['labels']}, half-step {report['half_step']}.")
    for key, target in [("opposite_turns","Finite opposite bills"),("whole_turns","Infinite energies")]:
        if key not in report:
            continue
        result = report[key]
        print(f"{target}: {result['cheaper'] or 'undecided'} after {result['cells_read']} cells.")
    if "descent" not in report:
        return
    gain = report["descent"]
    if gain["status"] == "strict_same_window":
        print(f"Starting from the original row, {gain['coefficient']} saves at least "
              f"{gain['saving_at_least']} in the same {gain['window']}-cell window.")
    else:
        print(f"Same-window descent certificate: {gain['status']}.")


if __name__ == "__main__":
    main()
