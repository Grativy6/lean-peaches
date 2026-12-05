"""Independent checks for signed turns, including the cutoff-142 reversal.

Run with --deep for an independent enclosure of its infinite signed interaction.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import ceil, gcd, lcm
import json
from pathlib import Path

from turn_direction import assess


@cache
def mu(n):
    # Divisor inversion is independent of the production factor sieve.
    if n == 1:
        return 1
    return -sum(mu(d) for d in range(1,n) if n % d == 0)


def weights(h):
    cs = {d: -Q(mu(d),d) for d in range(2,h+1) if mu(d)}
    cs[h+1] = sum((Q(mu(d),d) for d in range(1,h+1)), Q())
    assert sum(cs.values(), Q()) == 1
    return cs


def integer_row(cs):
    den = lcm(*(c.denominator for c in cs.values()))
    pairs = [(d,int(c*den)) for d,c in cs.items() if c]
    return den, pairs


def finite(h, expected):
    q = h+3
    cs = weights(h)
    amplitude = 1+sum(abs(c)*d for d,c in cs.items())
    w0 = max(h,ceil(amplitude**2))
    w = max(h,ceil((amplitude+Q(2*q+1,2*q))**2))
    assert (w0,w) == (expected["base_window"],expected["comparison_window"])
    den,pairs = integer_row(cs)
    signal = Q()
    base = Q()
    bend = Q()
    for k in range(1,w+1):
        err = Q(den-sum(c*(k%d) for d,c in pairs),den)
        move = k%q-k%(q+1)
        if k <= h:
            assert err == move == 0
        cell = Q(1,k*(k+1))
        signal += err*move*cell
        if k <= w0:
            base += err**2*cell
            bend += move**2*cell
        if k == w0:
            base_cross = signal
    for name,value in [("base_cross",base_cross),("opposite_turns",signal)]:
        verdict = expected[name]
        assert Q(verdict["lower"]) <= value <= Q(verdict["upper"])
    if expected["descent"]["status"] == "strict_same_window":
        p = Q(expected["descent"]["coefficient"])
        saving = 2*p*base_cross-p*p*bend
        assert max(h,ceil((amplitude+abs(p)*(2*q+1))**2)) == w0
        assert 0 < Q(expected["descent"]["saving_at_least"]) <= saving
        assert base >= saving
    return signal


def mean_product(a,b):
    # On a full period the centered residues have covariance (gcd²-1)/12.
    return Q((a-1)*(b-1),4) + Q(gcd(a,b)**2-1,12)


def separate_energy_bound(h, stop):
    """Second-moment upper bounds for two nonnegative tails; never use a signed mean."""
    cs = weights(h)
    q = h+3
    def raw_sq(d):
        return mean_product(d,d)
    def diff_sq(d,j):
        return raw_sq(d) + raw_sq(j) - 2*mean_product(d,j)
    def defect_sq(d):
        return 1 - (d-1) + raw_sq(d)
    var = sum(c*e*Q(gcd(d,j)**2-1,12) for d,c in cs.items() for j,e in cs.items())
    m = (1-sum(c*Q(d-1,2) for d,c in cs.items()))**2 + var
    radius = sum(abs(c)*d*defect_sq(d) for d,c in cs.items())
    # (Σ c x)^2 = Σ c x² − Σ_{i<j} c_i c_j (x_i−x_j)^2 when Σ c = 1.
    for (d,c),(j,e) in combinations(cs.items(),2):
        radius += abs(c*e)*lcm(d,j)*diff_sq(d,j)
    first = stop+1
    error_energy = m/first + radius/(first*(first+1))
    m_pair = diff_sq(q,q+1)
    move_energy = m_pair/first + q*(q+1)*m_pair/(first*(first+1))
    return error_energy * move_energy


def verify_reversal():
    h, stop = 142, 2**20
    den,pairs = integer_row(weights(h))
    scale = 2**72
    paid = errors = 0
    for k in range(1,stop+1):
        e = den-sum(c*(k%d) for d,c in pairs)
        delta = k%145-k%146
        amount, rem = divmod(e*delta*scale,den*k*(k+1))
        paid += amount
        errors += bool(rem)
    lower,upper = Q(paid,scale),Q(paid+errors,scale)
    risk = separate_energy_bound(h,stop)
    assert lower > 0 and lower**2 > risk
    actual = assess(h,2**19)
    finite_value = finite(h,actual)
    assert finite_value < 0 and actual["opposite_turns"]["cheaper"] == "minus"
    assert actual["whole_turns"]["cheaper"] == "plus"
    finite_only = assess(h,2**19,"finite")
    assert "whole_turns" not in finite_only
    assert finite_only["opposite_turns"] == actual["opposite_turns"]
    assert finite_only["visited"] == actual["comparison_window"] < actual["visited"]
    # A rational outward margin replaces a square root in the independent report.
    margin = Q(1,5000)
    assert risk <= margin**2 and lower > margin
    assert max(lower-margin,Q(actual["whole_turns"]["lower"])) <= min(upper+margin,Q(actual["whole_turns"]["upper"]))
    return {"cutoff":h,"independent_cells":stop,"independent_scale":scale,
            "positive_lower":str(lower-margin),"positive_upper":str(upper+margin),
            "cauchy_schwarz_tail_square_upper":str(risk),"primary":actual,
            "finite_only_cells":finite_only["visited"]}


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument("--deep",action="store_true")
    args.add_argument("--output",type=Path)
    options = args.parse_args()
    reports = [assess(h,2**17) for h in range(1,97)]
    for h in [*range(1,25),33,64,96]:
        finite(h,reports[h-1])
    assert Q(reports[14]["unweighted_period_mean"]) == Q(175,858)
    assert reports[14]["opposite_turns"]["cheaper"] == "minus"
    assert reports[15]["opposite_turns"]["cheaper"] == "plus"
    zero = assess(15,0)
    assert zero["opposite_turns"]["cheaper"] is None and zero["whole_turns"]["cheaper"] is None
    one = assess(15,2**17,"descent")
    assert one["descent"] == reports[14]["descent"] and "opposite_turns" not in one
    whole = assess(15,2**17,"whole")
    assert whole["whole_turns"] == reports[14]["whole_turns"] and "descent" not in whole
    result = {"cutoffs": [1,96], "scale":reports[0]["scale"],
              "finite_decided":sum(x["opposite_turns"]["cheaper"] is not None for x in reports),
              "whole_decided":sum(x["whole_turns"]["cheaper"] is not None for x in reports),
              "same_window_steps":sum(x["descent"]["status"]=="strict_same_window" for x in reports),
              "cutoff_15":reports[14]}
    if options.deep:
        result["reversal"]=verify_reversal()
    if options.output:
        options.output.write_text(json.dumps(result,indent=2)+"\n")
    print("Finite signs, whole signs and strict same-window steps over cutoffs 1 to 96:",
          result["finite_decided"],result["whole_decided"],result["same_window_steps"])
    if options.deep:
        print("142: negative for the finite bill, positive for the whole energy, independently enclosed.")


if __name__ == "__main__":
    main()
