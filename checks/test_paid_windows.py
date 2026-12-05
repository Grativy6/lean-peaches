"""Compare the accounting with literal residues, including a separate check of the infinite gain."""
import argparse
from fractions import Fraction as F
from math import ceil, lcm
import json
from pathlib import Path

from count_cells import balanced, read
from paid_windows import price, sweep, UNITS, SWEEP


def literal_rows(h):
    before, later = balanced(h), balanced(2*h)
    before[1] = later[1] = F(0)
    mixed = {d: F(before.get(d, 0)+later.get(d, 0), 2) for d in before.keys() | later.keys()}
    return before, later, mixed


def literal_window(h, row):
    return max(h, ceil((1+sum(abs(v) for v in row.values()))**2))


def finite(h, record):
    old, longer, mixed = literal_rows(h)
    w0, w1 = literal_window(h,old), literal_window(h,mixed)
    assert (w0, w1) == (record["old_window"],record["new_window"])
    before = kept = added = band = F()
    for k in range(1,w1+1):
        x, y, z = read(old,k), read(longer,k), read(mixed,k)
        assert 2*z == x+y
        if k <= h:
            assert x == y == z == 1
        if k <= 2*h:
            assert 4*(1-z)**2 == (1-x)**2
        width = F(1,k*(k+1))
        if k <= w0:
            before += (1-x)**2*width
            kept += (1-z)**2*width
            if k <= 2*h:
                band += (1-x)**2*width
        else:
            added += (1-z)**2*width
    values = {"old_bill":before, "midpoint_on_old":kept, "extra_charge":added,
              "net_saving":before-kept-added, "new_bill":kept+added, "old_saving":before-kept,
              "old_charge_through_double_cutoff":band}
    for field,v in values.items():
        left,right = record[field]
        assert left <= v*UNITS <= right, (h,field,v,record[field])
    return values


def integer_coefficients(weights, denominator):
    return [(d, int(F(c,d)*denominator)) for d,c in weights.items() if c]


def infinite_at_seventeen():
    # Literal modulo readings and one common integer denominator. No floor-sum sieve.
    h, cells, scale = 17, 131072, 10**9
    first, later, _ = literal_rows(h)
    den = lcm(*(F(c,d).denominator for row in (first,later) for d,c in row.items()))
    left, right = integer_coefficients(first,den), integer_coefficients(later,den)
    lower = 0
    for k in range(1,cells+1):
        e = den-sum(c*(k%d) for d,c in left)
        z = den-sum(c*(k%d) for d,c in right)
        lower += scale*(4*e**2-(e+z)**2) // (4*den**2*k*(k+1))
    loss = F(9*h*h,4*(cells+1))
    gain = F(lower,scale)-loss
    assert lower == 13969707 and gain > F(9,1000)
    return {"cutoff":h,"cells":cells,"scale":scale,"directed_integer_sum":lower,
            "worst_future_loss":str(loss),"whole_energy_saving_at_least":str(gain)}


def expensive_endpoints():
    """A held-out challenge ranked before reading any midpoint bills in these bands."""
    bands = [(257,511),(513,1023),(1025,2047),(2049,4095)]
    limit = 2*bands[-1][1]
    # Recover Möbius by divisor inversion rather than the factor sieve used to bill the rows.
    mu = [0]*(limit+1)
    mu[1] = 1
    for d in range(1,limit+1):
        for multiple in range(2*d,limit+1,d):
            mu[multiple] -= mu[d]
    slopes = [F()]
    for n in range(1,limit+1):
        slopes.append(slopes[-1]+F(mu[n],n))
    def score(h):
        return (2*h+1)*slopes[2*h]**2 - (h+1)*slopes[h]**2
    selected = []
    for lo,hi in bands:
        h = max(range(lo,hi+1), key=score)
        selected.append({"band":[lo,hi],"chosen":h,"receipt":price(h)})
    return selected


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    which = parser.add_mutually_exclusive_group()
    which.add_argument("--sweep",type=Path,help="check an existing sweep")
    which.add_argument("--record-sweep",type=Path,help="run the sweep and write its integer enclosures")
    parser.add_argument("--challenge",action="store_true",help="price four held-out endpoint stress cases")
    parser.add_argument("--output",type=Path)
    opts=parser.parse_args()
    cases=[*range(1,13),17,33]
    if opts.sweep or opts.record_sweep:
        data = json.loads(opts.sweep.read_text()) if opts.sweep else sweep()
        if opts.record_sweep:
            opts.record_sweep.write_text(json.dumps(data,separators=(",", ":"))+"\n")
        assert data["cutoffs"] == list(SWEEP)
        assert [r["cutoff"] for r in data["rows"]] == list(SWEEP)
        assert len(set(SWEEP)) == len(SWEEP)
        records={r["cutoff"]:r for r in data["rows"]}
    else:
        records={h:price(h) for h in cases}
    witness=None
    for h in cases:
        exact=finite(h,records[h])
        if h==17:
            witness={k:str(v) for k,v in exact.items()}
    study={"literal_cutoffs":cases,"cutoff_17_exact":witness,"whole_energy":infinite_at_seventeen()}
    if opts.challenge:
        study["held_out"] = expensive_endpoints()
    if opts.output:
        opts.output.write_text(json.dumps(study,indent=2)+"\n")
    print("Literal residue checks passed at",cases)
    print("The entire energy saving at 17 is greater than 9/1000.")


if __name__=="__main__":
    main()
