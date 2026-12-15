"""Direct controls for the price jump, the change of question and the smallest failing test."""
import argparse
from itertools import combinations, product
import json
from math import gcd, prod


def labels(primes, k):
    total = prod(primes)
    return [(p,total**k * (total//p)) for p in primes]


def verdict(values, m):
    answers = {x % m for x in values}
    if not answers:
        return "no_fit"
    if len(answers) == 1:
        return next(iter(answers))
    return "open"


def stamp(xs):
    if not xs:
        return None
    g = gcd(*(a-b for a in xs for b in xs))
    return min(xs) % g if g else min(xs), g


def verify():
    primes = (2,3,5,7,11,13)
    count = 0
    for n in range(2,len(primes)+1):
        for k in range(1,5):
            s = primes[:n]
            data = labels(s,k)
            full = [x for _,x in data]
            for p in [*primes,17,19,23,29,31,37,41,43,47]:
                for j in range(1,k+1):
                    assert verdict(full,p**j)==verdict(full[:2],p**j)
            assert stamp(full) == (0,prod(s)**k)
            for p,x in data:
                assert x % (p**(k+1)) != 0
                assert verdict(full,p**(k+1)) == "open"
                assert verdict([v for q,v in data if q!=p],p**(k+1)) == 0
            for r in range(n):
                for subset in combinations(full,r):
                    assert any(verdict(subset,p**(k+1)) != "open" for p in s)
                    count += 1
    print("20 prime rosters and depths,",count,"proper subsets checked")

    states = [x for i in range(1,5) for x in combinations(range(10),i)]
    assert [m for m in range(1,110) if verdict([54,62],m)!=verdict([54,62,68],m)] == [4,8]
    for xs in states:
        a,g = stamp(xs)
        for m in range(1,18):
            assert verdict(xs,m) == (a % m if g % m == 0 else "open")
    for x,y in combinations(states,2):
        if stamp(x) != stamp(y):
            m = next(i for i in range(1,12) if verdict(x,i) != verdict(y,i))
            assert any(m==p**j for p in primes for j in range(1,5))
    print(len(states),"nonempty sets and all pairwise comparisons through the first difference")
    tests = 0
    for cycle in product(range(5),repeat=4):
        safe = len({abs(cycle[i]-cycle[i-1]) for i in range(4)}) == 1
        seen = {}
        for xs in states:
            before = stamp(xs)
            after = stamp([cycle[x%4] for x in xs])
            if seen.setdefault(before,after)!=after:
                assert not safe
                break
        else:
            assert safe
        tests += 1
    print(tests,"four-position transformations checked")
    assert stamp([1,2])==stamp([1,2,3])
    assert verdict([1,4],3)==1 and verdict([1,4,9],3)=="open"


def make_board(n, depth, two):
    primes=[2,3,5,7,11,13][:n]
    values=labels(primes,depth)
    return {"questions":["value","paid","position"],"states":[
        {"id":"p"+str(p), "reading":"prime-power demonstration",
         "answers":{"value":str(x),"paid":"0","position":"0"}}
        for p,x in (values[:2] if two else values)]}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--board", type=int, choices=range(2,7), help="Emit a board for this many primes")
    ap.add_argument("--depth", type=int, default=1, choices=range(1,9))
    ap.add_argument("--two", action="store_true", help="Emit only the two rows of the short list")
    args=ap.parse_args()
    if args.board:
        print(json.dumps(make_board(args.board,args.depth,args.two),indent=2))
    elif not __debug__ or args.two or args.depth!=1:
        ap.error("Run without -O. Supply --board to select a depth or two rows")
    else:
        verify()
