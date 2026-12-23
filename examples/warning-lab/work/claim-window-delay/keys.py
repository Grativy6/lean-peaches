"""Finite census of identifying triples of rows. Separate from the Lean inventory."""
from arithmetic import ROOT,need,period,THREE
from math import gcd, factorial, comb
from itertools import combinations
from collections import Counter
from argparse import ArgumentParser
from pathlib import Path
import json

def census(rows):
    # For these 21 rows a modulus > max(rows) is silent. Replacing it
    # with 1 preserves every rejection and cannot create the original trio.
    menu=[(i,period(i)) for i in range(1,max(rows)+1) if gcd(i,factorial(17))==1]
    size=len(menu)
    # Bit i is set when this particular pair rejects rows[i].
    pairs=[[sum(1<<i for i,n in enumerate(rows)
             if n%p<=17 and n%q<=17 and (n%p-n%q)%gcd(t,u))
             for p,t in menu] for q,u in menu]
    possible=set()
    for i,(a,_) in enumerate(menu):
        for j in range(i,size):
            for k in range(j,size):
                if (a,menu[j][0],menu[k][0])==THREE:continue
                possible.add(pairs[i][j]|pairs[i][k]|pairs[j][k])
    need(max(x.bit_count() for x in possible)<len(rows),"unexpected alternative")
    def keys(n):
        result=[]
        for entry in combinations(range(len(rows)),n):
            required=sum(1<<i for i in entry)
            if all((m&required)!=required for m in possible):
                result.append([rows[i] for i in entry])
        return result
    need(not keys(2),"smaller identifying set")
    wins=keys(3)
    need(len(wins)==28 and [38,47,142] in wins,"triple count")
    need(all((142 in w)!=(143 in w) for w in wins),"markers")
    left,right=rows.index(142),rows.index(143)
    need(all((m>>left&1)==(m>>right&1) for m in possible),"142 and 143 split")
    print("PASS",size,"moduli,",comb(size+2,3),"ordered-by-size trios including repetition,",
          len(possible),"distinct alternate masks")
    print("PASS",len(wins),"identifying triples among",comb(len(rows),3))
    print("PASS identifying rows by frequency",Counter(x for w in wins for x in w))
    return dict(keys=wins,moduli=size,panels=comb(size+2,3),masks=len(possible))

if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("--save",type=Path,help="write a new summary")
    args=cli.parse_args()
    result=census(json.loads((ROOT/"survey.json").read_bytes())["clocks"]["rows"])
    if args.save:
        with args.save.open("x") as f:json.dump(result,f,indent=2);f.write("\n")
    if (ROOT/"keys.json").exists():need(result==json.loads((ROOT/"keys.json").read_bytes()),"changed")
