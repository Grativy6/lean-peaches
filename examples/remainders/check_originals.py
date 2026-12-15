"""Direct controls for sublists, prime covers and individual withdrawals."""
import argparse
from itertools import combinations, product
import json
from math import prod

from check import stamp, verdict


def parts(items):
    for n in range(len(items)+1):
        yield from combinations(items, n)


def odd_primes(n):
    primes = []
    x = 3
    while len(primes) < n:
        if all(x%p for p in primes if p*p <= x):
            primes.append(x)
        x += 2
    return primes


def copies(count, k):
    primes = odd_primes(count)
    m = prod(primes)
    return [0]*k + sorted(m//p for p in primes) + [1]*k


def same_after(values, chosen, gone):
    # This control uses literal positive remainders. For m > max(values),
    # x % m = x for every observation in both lists.
    full = [v for i,v in enumerate(values) if i not in gone]
    kept = [v for i,v in enumerate(values) if i in chosen and i not in gone]
    return all(verdict(full,m) == verdict(kept,m) for m in range(1,max(values)+2))


def direct_counts():
    total = 0
    for k in (1,2):
        values = copies(3,k)
        ids = range(len(values))
        for allowance in range(3):
            permitted = [s for s in parts(ids)
                         if all(same_after(values,s,gone) for gone in parts(ids)
                                if len(gone)<=allowance)]
            assert len(permitted[0]) == (len(ids) if allowance>=k else 2*(allowance+1))
            print(values, "up to",allowance,"losses, minimum",len(permitted[0]),
                  "rows,",len(permitted),"sufficient selections")
            total += 2**len(values)
    return total


def covers():
    labels = {3,5,7}
    options = list(map(set,parts(sorted(labels))))
    comparisons = 0
    for family in product(options,repeat=4):
        if set.union(*family)!=labels:
            continue
        encoded = [prod(labels-option) for option in family]
        for indices in parts(range(len(encoded))):
            kept = [encoded[i] for i in indices]
            assert stamp(kept)!=(0,1)
            covered = set().union(*(family[i] for i in indices))
            assert (stamp([0,*kept])==(0,1))==(covered==labels)
            comparisons += 1
    return comparisons


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--labels",type=int,help="Print a JSON list using this many odd primes")
    parser.add_argument("--copies",type=int,default=1,help="Number of separate zeros and ones")
    args = parser.parse_args()
    if args.labels is not None:
        if args.labels<1 or args.copies<1:
            parser.error("Use positive counts")
        print(json.dumps(copies(args.labels,args.copies)))
    else:
        if not __debug__:
            parser.error("Enable assertions for the controls")
        print(direct_counts(),"selection and allowance combinations")
        print(covers(),"cover comparisons")
