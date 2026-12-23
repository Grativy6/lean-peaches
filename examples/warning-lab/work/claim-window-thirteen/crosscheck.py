"""Exact arithmetic check of the finite lists. Uses only Python's standard library."""
import argparse
import ast
import json
from math import comb, lcm, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def divisors(bound, k):
    # Every prime divisor of the bound is at most k.
    left = bound
    out = [1]
    for p in range(2, k+1):
        unit = 1
        prev = out.copy()
        while left % p == 0:
            left //= p
            unit *= p
            out.extend(x * unit for x in prev)
    require(left == 1 and len(set(out)) == len(out), "factor list")
    return sorted(out)

def run(k):
    odds = list(range(1,k+1,2))
    L = lcm(*odds)
    D = prod(odds)
    # The common multiple differs from the product by an odd factor.
    H = sum(L // d for d in odds)
    depth = (k-1).bit_length()-1 + (H & -H).bit_length()-1
    bound = L << depth
    ns = [x-1 for x in divisors(bound,k) if x >= 2*k+2]
    values = []
    hits = []
    for n in ns:
        # Pascal pairs give a different evaluation from the Lean recurrence.
        count = sum(comb(n+1,j) for j in odds)
        if count.bit_count() == 1:
            hits.append(n)
        if k == 13:
            require(count == sum(comb(n,j) for j in range(14)), "thirteen direct count")
            values.append((n,count))
    if k == 13:
        require(sum(1 for x in divisors(D << depth, k) if x>=28) == 234, "old bound")
        require([n for n,s in values if s%2048==0] == [27,5147], "11 bits")
        require([n for n,s in values if s%4096==0] == [27], "12 bits")
        require(len(values)==171 and hits==[27], "classification")
        require(dict(values)[5147] % 4096 == 2048, "counterexample at eleven")
        require([j for j in range(27) if sum(comb(27,i) for i in range(j+1)).bit_count()==1] == [0,13], "reverse check")
    return dict(k=k, bound=str(bound), rows=len(ns), hits=list(map(str,hits)),
                trail=[sum(1 for _,s in values if s%(1<<b)==0) for b in range(14)] if values else [])

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--lean",type=Path,help="Compare the output of Explore.lean")
    ap.add_argument("--write",action="store_true",help="Create the reference file only if absent")
    args=ap.parse_args()
    results=[run(k) for k in range(3,42,2)]
    path=ROOT/'explored.json'
    if args.write:
        with path.open('x',encoding='utf8') as f:
            json.dump(results,f,indent=2)
            f.write('\n')
    require(json.loads(path.read_bytes())==results,"record differs")
    if args.lean:
        lines=args.lean.read_text(encoding="utf8").strip().splitlines()
        require(len(lines)==len(results),"unexpected Lean run length")
        for line,r in zip(lines,results):
            k,b,n,w=line.split(" ",3)
            require((int(k),b,int(n),list(map(str,ast.literal_eval(w))))==
                    (r["k"],r["bound"],r["rows"],r["hits"]), "Lean result at "+k)
        print("PASS executable comparison, 20 odd allowances from 3 through 41")
    print("PASS independent arithmetic,",sum(r["rows"] for r in results),"eligible rows")
    print("PASS old count 234, reduced count 171, last two at 11 bits, unique at 12")
    print("PASS fixed run count 27, paid warnings only at allowances 0 and 13")

if __name__ == "__main__":
    main()
