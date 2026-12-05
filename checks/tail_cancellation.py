"""Measure opposite-sign savings and bound the whole unsigned charge on cutoff intervals."""
import argparse
from fractions import Fraction
from itertools import accumulate
from math import isqrt, lcm
from pathlib import Path
import json

from count_cells import balanced

SCALE = 1 << 44
BILL_SCALE = 10**12


def ceil_div(n, d):
    return -(-n // d)


def mobius_table(limit):
    """Signed bytes, encoded as 1, 255 and 0. The table is deterministic."""
    primes = bytearray(b"\x01") * (limit + 1)
    primes[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if primes[p]:
            primes[p*p::p] = bytes((limit - p*p)//p + 1)
    mu = bytearray(b"\x01") * (limit + 1)
    mu[0] = 0
    flip = bytes.maketrans(b"\x01\xff", b"\xff\x01")
    for p, prime in enumerate(primes):
        if prime:
            mu[p::p] = mu[p::p].translate(flip)
            if p*p <= limit:
                mu[p*p::p*p] = bytes((limit - p*p)//(p*p) + 1)
    return memoryview(mu).cast("b")


def horizon(h):
    return max(256, 2*h+1, ceil_div(h*(1+isqrt(h-1)), 2))


class Tables:
    def __init__(self, limit):
        self.limit = limit
        last = horizon(limit)
        mu = mobius_table(last)
        self.bins = []
        start, mertens = 1, 0
        while start <= last:
            stop = min(last, start + start//32)
            values = list(accumulate(mu[start:stop+1], initial=mertens))
            # The initial value belongs to the preceding bin.
            block = values[1:]
            self.bins.append((start, stop, min(block), max(block)))
            mertens = block[-1]
            start = stop + 1

        # Entry n holds lower/upper bounds for (n+1)*S_n-M(n) and a
        # uniform upper bound on |1-b_n(k)|. All are in units of 1/SCALE.
        self.rows = [(0, 0, 0)]
        lower = upper = mertens = positives = negatives = 0
        for n in range(1, 2*limit+1):
            weight = mu[n]
            mertens += weight
            lower += (SCALE*weight)//n
            upper += ceil_div(SCALE*weight, n)
            anchor_lo, anchor_hi = (n+1)*lower, (n+1)*upper
            if n > 1:
                positives += weight < 0
                negatives += weight > 0
            cap = max((1+negatives)*SCALE + max(0,-anchor_lo),
                      (positives-1)*SCALE + max(0,anchor_hi))
            self.rows.append((anchor_lo - SCALE*mertens, anchor_hi - SCALE*mertens, cap))

    def bands(self, h, u):
        """Both constituents range over the same integer family h <= H <= u."""
        return [Envelope(n*h + 1, self.rows[n*h:n*u+1:n]) for n in (1, 2)]


class Envelope:
    def __init__(self, first, rows):
        self.first = first
        self.drift_lo = min(row[0] for row in rows)
        self.drift_hi = max(row[1] for row in rows)
        self.cap = max(row[2] for row in rows)
        self.pos_peak = self.neg_peak = 0
        self.pos_slope = self.neg_slope = 0

    def extend(self, start, stop, minimum, maximum):
        if stop < self.first:
            return
        label = max(start, self.first)
        pos = max(self.pos_peak, maximum*SCALE + self.drift_hi)
        neg = max(self.neg_peak, -minimum*SCALE - self.drift_lo)
        self.pos_slope += ceil_div(pos-self.pos_peak, label)
        self.neg_slope += ceil_div(neg-self.neg_peak, label)
        self.pos_peak, self.neg_peak = pos, neg


def family_bound(tables, h, u):
    first, second = tables.bands(h, u)
    cap = first.cap + second.cap
    end = horizon(u)
    total = 0
    for start, stop, minimum, maximum in tables.bins:
        if start > end:
            break
        last = min(stop, end)
        for row in (first, second):
            row.extend(start, last, minimum, maximum)
        left = max(start, h+1)
        if last < left:
            continue
        slope = max(first.pos_slope, first.neg_slope) + max(second.pos_slope, second.neg_slope)
        # The linear and the uniform caps both apply at every address in the bin.
        linear = ceil_div(BILL_SCALE*slope**2*(last-left+1), 4*SCALE**2)
        flat = ceil_div(BILL_SCALE*cap**2*(last-left+1), 4*SCALE**2*left*(last+1))
        total += min(linear, flat)
    total += ceil_div(BILL_SCALE*cap**2, 4*SCALE**2*(end+1))
    return total


def literal_data(h):
    rows = [balanced(n) for n in (h, 2*h)]
    for row in rows:
        row[1] = Fraction(0)
    den = lcm(*(Fraction(w,d).denominator for row in rows for d,w in row.items()))
    labels = [tuple((d, int(Fraction(w,d)*den)) for d,w in row.items() if w) for row in rows]
    mixed = {d:(rows[0].get(d,0)+rows[1].get(d,0))/Fraction(2) for d in rows[0].keys()|rows[1].keys()}
    amp = 1 + sum(map(abs, mixed.values()))
    square = amp**2
    window = max(h, ceil_div(square.numerator, square.denominator))
    return den, labels, window


def literal_price(h):
    den, labels, window = literal_data(h)
    totals = {k:[0,0] for k in ("bill","aligned","credit","reinforcement")}
    counts = {k:0 for k in ("opposite","same","zero")}
    examples = {}
    for k in range(h+1, window+1):
        x, y = [den - sum(c*(k%d) for d,c in row) for row in labels]
        product = x*y
        if k > 2*h:
            sign = "opposite" if product < 0 else ("same" if product > 0 else "zero")
            counts[sign] += 1
            if sign not in examples:
                examples[sign] = [k,str(Fraction(x,den)),str(Fraction(y,den))]
        cost_den = 4*den**2*k*(k+1)
        numerators = {"bill":(x+y)**2, "aligned":(abs(x)+abs(y))**2,
                      "credit":4*max(-product,0), "reinforcement":4*max(product,0)}
        for label, numerator in numerators.items():
            scaled = BILL_SCALE*numerator
            totals[label][0] += scaled//cost_den
            totals[label][1] += ceil_div(scaled,cost_den)
    return {"cutoff":h,"window":window,"after_2H":counts,"witnesses":examples,
            "units_per_one":BILL_SCALE,"intervals":totals}


def small_whole_bound(h):
    den, rows, _ = literal_data(h)
    end = max(128, 16*h)
    caps = [max(den + sum((-c)*(d-1) for d,c in row if c<0),
                sum(c*(d-1) for d,c in row if c>0)-den) for row in rows]
    total = 0
    for k in range(h+1, end+1):
        num = sum(abs(den - sum(c*(k%d) for d,c in row)) for row in rows)
        total += ceil_div(BILL_SCALE*num**2, 4*den**2*k*(k+1))
    return total + ceil_div(BILL_SCALE*sum(caps)**2, 4*den**2*(end+1))


def certify(limit):
    tables = Tables(limit)
    intervals = []
    def cover(lo, hi):
        upper = family_bound(tables, lo, hi)
        method = "mertens"
        if upper**2 > (lo+1)*BILL_SCALE**2:
            if lo < hi:
                middle = (lo+hi)//2
                cover(lo, middle)
                cover(middle+1, hi)
                return
            if lo <= 128:
                upper = min(upper, small_whole_bound(lo))
                method = "mertens or literal head"
        intervals.append([lo,hi,upper,method,upper**2 <= (lo+1)*BILL_SCALE**2])
    lo = 1
    while lo <= limit:
        hi = min(limit, lo + lo//8)
        cover(lo, hi)
        lo = hi + 1
    return {"target":"infinite charge with both errors aligned at every cell",
            "units_per_one":BILL_SCALE,"limit":limit,"last_mertens_input":horizon(limit),
            "bands":intervals,"covered":sum(hi-lo+1 for lo,hi,_,_,ok in intervals if ok)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--point", type=int, help="signs and weighted credit in one actual window")
    mode.add_argument("--cover", type=int, help="test every positive integer cutoff through this limit")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--json", action="store_true", help="show the exact integer bounds")
    args = parser.parse_args()
    n = args.point if args.point is not None else args.cover
    if n < 1:
        parser.error("the cutoff must be positive")
    result = literal_price(n) if args.point is not None else certify(n)
    body = json.dumps(result, separators=(",",":")) + "\n"
    if args.output:
        args.output.write_text(body)
    elif args.json:
        print(body, end="")
    elif args.point is not None:
        print(f"H = {n}. Window = {result['window']}. Post-2H addresses: {result['after_2H']}.")
        for field in ("bill","aligned","credit"):
            lo, hi = result["intervals"][field]
            print(f"{field}: [{lo}, {hi}] / {BILL_SCALE}")
    else:
        print(f"The whole aligned charge passes at {result['covered']} of {n} consecutive cutoffs.")
        print(f"{len(result['bands'])} covering intervals. Last Mertens input: {result['last_mertens_input']}.")


if __name__ == "__main__":
    main()
