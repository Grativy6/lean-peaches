"""Independent checks by divisor inversion, exact fractions, and quotient intervals."""
import argparse
from array import array
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import accumulate
from pathlib import Path
import json

from tail_cancellation import BILL_SCALE, certify, horizon, literal_price

PRECISION = 1 << 56


def upper(n, d):
    return -((-n)//d)


def euler_mobius(limit):
    """Each composite is generated once with its smallest prime factor."""
    primes = array("I")
    composite = bytearray(limit+1)
    mu = array("b", [0]) * (limit+1)
    mu[1] = 1
    for n in range(2, limit+1):
        if not composite[n]:
            primes.append(n)
            mu[n] = -1
        for p in primes:
            multiple = n*p
            if multiple > limit:
                break
            composite[multiple] = 1
            if n % p == 0:
                break
            mu[multiple] = -mu[n]
    return mu


class QuotientBounds:
    """Range extrema of M from a different sieve and a finer address partition."""
    def __init__(self, limit):
        end = horizon(limit)
        mu = euler_mobius(end)
        mertens = array("i", accumulate(mu))
        self.starts = []
        lows, highs = [], []
        a = 1
        while a <= end:
            b = min(end, a + a//96)
            segment = mertens[a:b+1]
            self.starts.append(a)
            lows.append(min(segment))
            highs.append(max(segment))
            a = b+1
        self.lows, self.highs = [lows], [highs]
        length = 1
        while 2*length <= len(lows):
            low, high = self.lows[-1], self.highs[-1]
            self.lows.append([min(left,right) for left,right in zip(low,low[length:])])
            self.highs.append([max(left,right) for left,right in zip(high,high[length:])])
            length *= 2
        self.anchors = [(0,0,0)]
        slope, uncertainty, supported = 0, 0, 0
        for n in range(1, 2*limit+1):
            quotient, rem = divmod(mu[n]*PRECISION, n)
            slope += quotient
            uncertainty += rem != 0
            supported += n > 1 and mu[n] != 0
            low = (n+1)*slope
            high = (n+1)*(slope+uncertainty)
            offset = mertens[n]*PRECISION
            drift = (low-offset, high-offset)
            # Center each remainder column at 1/2. The sum of the normalized
            # weights is 1+drift, and their absolute sum is supported+|anchor|.
            cap = upper(max(abs(PRECISION-z) for z in drift) +
                        supported*PRECISION + max(abs(low),abs(high)), 2)
            self.anchors.append((*drift,cap))

    def extrema(self, a, b):
        i = bisect_right(self.starts, a)-1
        j = bisect_right(self.starts, b)-1
        power = (j-i+1).bit_length()-1
        last = j-(1<<power)+1
        return min(self.lows[power][i], self.lows[power][last]), max(self.highs[power][i], self.highs[power][last])

    def band(self, first, last, step):
        rows = self.anchors[first:last+1:step]
        return min(x[0] for x in rows), max(x[1] for x in rows), max(x[2] for x in rows)

    def bound(self, h, u):
        end = horizon(u)
        anchors = [self.band(h,u,1), self.band(2*h,2*u,2)]
        bounds = 0
        start = h+1
        while start <= end:
            stop = min(end, start+start//48)
            sizes = []
            for scale, (drift_lo, drift_hi, cap) in zip((1,2),anchors):
                required = start//(scale*u+1)
                possible = stop//(scale*h+1)
                low = high = 0
                for j in range(1, possible+1):
                    lower_arg = max(scale*h+1,start//j)
                    upper_arg = stop//j
                    mn,mx = self.extrema(lower_arg,upper_arg)
                    lower_lap = mn*PRECISION + drift_lo
                    upper_lap = mx*PRECISION + drift_hi
                    if j > required:
                        lower_lap = min(0,lower_lap)
                        upper_lap = max(0,upper_lap)
                    low += lower_lap
                    high += upper_lap
                sizes.append(min(cap,max(-low,high)))
            bounds += upper(BILL_SCALE*sum(sizes)**2*(stop-start+1),4*PRECISION**2*start*(stop+1))
            start = stop+1
        return bounds+upper(BILL_SCALE*sum(row[2] for row in anchors)**2,4*PRECISION**2*(end+1))


def exact_point(h, record):
    win = record["window"]
    # Build mu by the identity sum_{d|n} mu(d) = [n=1].
    mu = [0]*(max(win,2*h)+1)
    mu[1] = 1
    for d in range(1, len(mu)):
        for multiple in range(2*d,len(mu),d):
            mu[multiple] -= mu[d]
    mertens = list(accumulate(mu))
    drift = {n:(n+1)*sum((Fraction(mu[d],d) for d in range(1,n+1)),Fraction())-mertens[n] for n in (h,2*h)}
    totals = dict.fromkeys(("bill","aligned","credit","reinforcement"),Fraction())
    signs = Counter()
    for k in range(1, win+1):
        x,y = [sum((mertens[k//j]+drift[n] for j in range(1,k//(n+1)+1)),Fraction()) for n in (h,2*h)]
        denominator = k*(k+1)
        totals["bill"] += ((x+y)/2)**2/denominator
        totals["aligned"] += ((abs(x)+abs(y))/2)**2/denominator
        totals["credit"] += Fraction(max(-x*y,0),denominator)
        totals["reinforcement"] += Fraction(max(x*y,0),denominator)
        if k > 2*h:
            sign = "opposite" if x*y < 0 else ("same" if x*y > 0 else "zero")
            signs[sign] += 1
            if record["witnesses"].get(sign,[0])[0] == k:
                assert record["witnesses"][sign] == [k,str(x),str(y)]
    assert totals["bill"]+totals["credit"] == totals["aligned"]
    assert all(signs[key]==n for key,n in record["after_2H"].items())
    for key,total in totals.items():
        lo,hi = record["intervals"][key]
        assert lo <= total*BILL_SCALE <= hi
    return totals


def run(limit):
    point = literal_price(17)
    exact = exact_point(17,point)
    assert exact["bill"] < Fraction(23,1000) < exact["aligned"]
    assert point["after_2H"] == {"opposite":91,"same":167,"zero":0}
    for h in (1,2,3,7,12):
        exact_point(h,literal_price(h))
    primary = certify(limit)
    independent = QuotientBounds(limit)
    checked = []
    position = 1
    for start,stop,_,_,_ in primary["bands"]:
        assert start == position and start <= stop <= limit
        bound = independent.bound(start,stop)
        checked.append([start,stop,bound,bound**2 <= (start+1)*BILL_SCALE**2])
        position = stop+1
    assert position == limit+1
    primary["independent_quotient_bands"] = checked
    primary["independent_covered"] = sum(b-a+1 for a,b,_,ok in checked if ok)
    primary["point_17"] = point
    primary["cutoff_17_exact"] = {k:str(v) for k,v in exact.items()}
    return primary


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--limit",type=int,default=256)
    cli.add_argument("--output",type=Path)
    args = cli.parse_args()
    if args.limit < 1:
        cli.error("the cutoff must be positive")
    result = run(args.limit)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(f"Direct signs at H=17: {result['point_17']['after_2H']}.")
    print(f"Record envelope: {result['covered']}/{args.limit}. Quotient intervals: {result['independent_covered']}/{args.limit}.")


if __name__ == "__main__":
    main()
