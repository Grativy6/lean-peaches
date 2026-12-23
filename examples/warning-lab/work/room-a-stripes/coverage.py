"""Reconstruct the sufficient classes from the 127 losses and compare to Lean.
All arithmetic is integral. This script checks the coverage statistic and the
connection to the census. The all-k implication is proved separately in Lean.
"""
from collections import Counter
from math import comb
from pathlib import Path
import hashlib
import json
import re
import sys

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[1]/"receipt-archives/2026-12-22-room-a-stripes"

def require(ok,why):
    if not ok:
        raise ValueError(why)

def order(z):
    require(z!=0,"zero order")
    return (z & -z).bit_length()-1

def cell(k,a,d,n):
    # Expand every coefficient at the cutoff and strip common powers of two.
    # This multiplies all the factors for each interpolation term separately.
    p = [0]*(n+1)
    for j in range(n+1):
        term = [(-2)**j*comb(k,j)]
        for i in range(n+1):
            if i==j:
                continue
            term = [x*(a-i)+(y<<d) for x,y in zip(term+[0],[0]+term)]
        p = [x+y for x,y in zip(p,term)]
    h = min(order(x) for x in p if x)
    odd = [i for i,z in enumerate(p) if z>>h & 1]
    cost = [d if a==i else min(d,order(a-i)) for i in range(n+1)]
    c = sum(cost)
    require(h+d<=c+n and h+1<=4*d,(k,a,d,n,h,c))
    bits = max(max(h+1-c,0)+cost[j]-j+j.bit_length()-1 for j in range(1,n+1))
    return h,odd,bits

def packet(k,a,d,n):
    (h,p,e),(i,l,f),(j,r,g) = [cell(k,x,s,n) for x,s in ((a,d),(a,d+1),(a+2**d,d+1))]
    require(l==r==[0] and p in ([0,2],[0,1,2],[2]),(k,a,d,p,l,r))
    b = max(e,f,g)
    return k%(2**b),b,a,d,n,h,i,j

def summary():
    lean = HERE/"StripeTable.lean"
    data = lean.read_text().split("def table : List Row := [",1)[1].split("]",1)[0]
    rows = [tuple(map(int,w.split(", "))) for w in re.findall(r"⟨([^⟩]+)⟩",data)]
    require(len(rows)==len(set(rows))==21,"table length")
    observed = Counter()
    for line in (OUT/"losses.txt").read_text().splitlines():
        k,a,d,loss,P,X,Y,m,u,v,L,A,B = map(int,line.split())
        observed[packet(k,a,d,max(m,u,v))] += 1
    require(list(observed)==rows,"classes, centres or orders differ")
    period = 2**max(t[1] for t in rows)
    def matches(k):
        return [t for t in rows if k % (2**t[1]) == t[0]]
    selected = [k for k in range(period) if matches(k)]
    require(all(len(matches(k))==1 for k in selected),"overlap")
    require(len(selected)==sum(period//(2**t[1]) for t in rows)==989,"density")
    failed = []
    census = (HERE.parent/"claim-window-roots"/"census.txt")
    original = [tuple(map(int,line.split())) for line in census.read_text().splitlines()]
    require([r[0] for r in original]==list(range(2,2049)), "census scope")
    for k,count,_,unfinished,_ in original:
        require(unfinished==0 and k-count==2*len(matches(k)),("mismatch",k))
        if k!=count:
            failed.append(k)
    require(len(failed)==127, "missing loss")
    return dict(table=rows,observations=[observed[t] for t in rows],period=period,covered=len(selected),
                outside_per_period=sum(k%32 not in (14,27) for k in selected),
                census=[2,2048],matched_deficits=len(failed),
                outside=[k for k in failed if k%32 not in (14,27)],
                missed=[k for k in range(2,2049) if k%32 in (14,27) and k not in failed],
                sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in [Path(__file__),lean,OUT/"losses.txt",census]})

if __name__=="__main__":
    report = json.dumps(summary(),indent=2)+"\n"
    receipt = OUT/"coverage.json"
    if sys.argv[1:]==["--record"]:
        with receipt.open("x") as f:
            f.write(report)
    else:
        require(sys.argv[1:]==[] and receipt.read_text()==report,"different coverage")
    print(report[report.find('"period"'):report.find('"sha256"')].strip())
