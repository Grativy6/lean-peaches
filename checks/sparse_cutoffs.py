"""Nominate by one reading before pricing any selected row."""
import argparse
from array import array
from fractions import Fraction
from itertools import accumulate
from math import isqrt
from pathlib import Path
import json

from tail_cancellation import BILL_SCALE, Tables, family_bound, literal_price, mobius_table
from test_tail_cancellation import QuotientBounds, euler_mobius, exact_point


def prime_flags(top):
    flags = bytearray(b"\x01")*(top+1)
    flags[:2] = bytes(2)
    for prime in range(2,isqrt(top)+1):
        if flags[prime]:
            flags[prime*prime::prime] = bytes((top-prime*prime)//prime+1)
    return flags


def trial_prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))


def exact_signal(h, mu):
    def drift(n):
        slope = sum((Fraction(mu[d], d) for d in range(1,n+1)), Fraction())
        return (n+1)*slope - sum(mu[1:n+1])
    return abs(2*sum(mu[1:2*h+2]) + drift(h) + drift(2*h))/2


def nominate(last_shell, alternate=False):
    top = 2*4**last_shell
    limit = 2*top+1
    mu = (euler_mobius if alternate else mobius_table)(limit)
    flags = prime_flags(limit) if not alternate else None
    mertens = array("i", accumulate(mu))
    scale = 1 << (128 if alternate else 80)
    low = high = 0
    offsets = [(0,0)]
    for n in range(1,2*top+1):
        quotient, rem = divmod(scale*mu[n],n)
        low += quotient
        high += quotient + (rem != 0)
        offsets.append(((n+1)*low-scale*mertens[n],(n+1)*high-scale*mertens[n]))

    reports = []
    for j in range(last_shell+1):
        left = 4**j
        candidates = []
        for h in range(left,2*left+1):
            p = 2*h-1
            if not (trial_prime(p) if alternate else flags[p]):
                continue
            lo = 2*scale*mertens[2*h+1] + offsets[h][0] + offsets[2*h][0]
            hi = 2*scale*mertens[2*h+1] + offsets[h][1] + offsets[2*h][1]
            candidates.append((h,max(lo,-hi,0),max(-lo,hi)))
        assert candidates
        # Refine all overlaps with the smallest upper bound. Every discarded
        # candidate has a strictly larger exact score than at least one retained one.
        upper = min(hi for _,_,hi in candidates)
        finalists = [(h,lo,hi) for h,lo,hi in candidates if lo <= upper]
        if len(finalists) > 1:
            winner = min((exact_signal(h,mu),h) for h,_,_ in finalists)[1]
        else:
            winner = finalists[0][0]
        _,lo,hi = next(row for row in finalists if row[0] == winner)
        reports.append({"j":j,"band":[left,2*left],"eligible":len(candidates),"cutoff":winner,
                        "prime":2*winner-1,"score_interval":[lo,hi],"score_denominator":2*scale,
                        "overlapping_finalists":len(finalists)})
    return reports


def study(last_shell):
    primary = nominate(last_shell)
    alternate = nominate(last_shell,alternate=True)
    for a,b in zip(primary,alternate,strict=True):
        assert (a["cutoff"],a["eligible"]) == (b["cutoff"],b["eligible"])
        ulo,uhi = a["score_interval"]
        vlo,vhi = b["score_interval"]
        assert ulo*b["score_denominator"] <= vhi*a["score_denominator"]
        assert vlo*a["score_denominator"] <= uhi*b["score_denominator"]
    maximum = max(r["cutoff"] for r in primary)
    records = Tables(maximum)
    for row in primary:
        h = row["cutoff"]
        row["record_upper"] = family_bound(records,h,h)
    del records
    quotients = QuotientBounds(maximum)
    controls = []
    for row in primary:
        h = row["cutoff"]
        row["quotient_upper"] = quotients.bound(h,h)
        row["both_pass"] = max(row["record_upper"],row["quotient_upper"])**2 <= (h+1)*BILL_SCALE**2
        if row["j"] > 2:
            continue
        # Independent modular readings and literal finite bills at every
        # eligible cutoff; the target comparison is normalized for each H.
        bills = {}
        direct_scores = {}
        from tail_cancellation import literal_data
        for n in range(row["band"][0],row["band"][1]+1):
            if trial_prime(2*n-1):
                den,weights,_ = literal_data(n)
                k = 2*n+1
                direct_scores[n] = abs(1-sum((Fraction(c*(k%d),2*den) for v in weights for d,c in v),Fraction()))
                exact = exact_point(n,literal_price(n))
                bills[n] = exact["bill"]**2/(n+1)
        assert h == min(direct_scores,key=lambda n:(direct_scores[n],n))
        cheapest = min(bills,key=lambda n:(bills[n],n))
        controls.append({"j":row["j"],"nominee":h,"least_normalized_bill":cheapest,
                         "actual_bill_ratio_nominee":str(bills[h]),"actual_bill_ratio_best":str(bills[cheapest]),
                         "nominee_signal":str(direct_scores[h]),"other_signal":str(direct_scores[cheapest])})
    return {"bill_units_per_one":BILL_SCALE,"selection":"least absolute first shared error, least cutoff on ties",
            "shells":primary,"small_shell_controls":controls}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last-shell",type=int,default=3)
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    if args.last_shell < 0:
        parser.error("the shell index must be nonnegative")
    result = study(args.last_shell)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+"\n")
    for row in result["shells"]:
        print(f"Shell {row['j']}: H={row['cutoff']}, {row['eligible']} candidates, "
              f"two whole-budget checks {'pass' if row['both_pass'] else 'inconclusive'}.")
    for row in result["small_shell_controls"]:
        print(f"Shell {row['j']} nominates {row['nominee']}; least normalized bill at {row['least_normalized_bill']}.")


if __name__ == "__main__":
    main()
