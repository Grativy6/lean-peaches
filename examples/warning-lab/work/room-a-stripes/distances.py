"""Finite controls for the full-count theorem using original binomial sums.
No calls to the polynomial reader, the interpolation formula or a Lean evaluator.
"""
from math import comb
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[1]/"receipt-archives/2026-12-22-room-a-stripes"
BASE = HERE.parent/"claim-window-roots"/"census.txt"


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def ways(n,k):
    return sum(comb(n,i) for i in range(k+1))


def order(x):
    require(x!=0,"order at zero")
    return (x & -x).bit_length()-1


def run():
    census = {}
    for line in BASE.read_text().splitlines():
        k,n,_,unfinished,_ = map(int,line.split())
        require(unfinished==0,"unfinished row")
        census[k] = n
    require(sorted(census)==list(range(2,2049)),"census range")
    words = 0
    fast = 0
    silent = 0
    depth = 6
    for k in range(1,65):
        m = k.bit_length()-1
        p = 1<<m
        active = 0
        for a in range(p):
            # Directly check every word through six extra bits.
            vals = [ways(a+p*t,k)%(1<<depth) for t in range(1<<depth)]
            words += len(vals)
            if ways(a,k-p)%2:
                active += 1
                fast += 1
                require(sorted(vals)==list(range(1<<depth)),(k,a,"permutation"))
                label = vals.index(0)
                for q in range(depth+1):
                    for t,value in enumerate(vals):
                        require((value%(1<<q)==0)==((label-t)%(1<<q)==0),(k,a,t,q))
            else:
                silent += 1
                require(vals[0]%2==vals[1]%2==0,(k,a,"bad obstruction"))
        require(active==1<<(m+1-k.bit_count()),(k,"wrong guaranteed count"))
        require((active==p)==(k==p),(k,"all classes"))
        require(active<=census.get(k,1)<=k,(k,"bracket"))
    sample = []
    positions = 0
    for m in range(7):
        p = 1<<m
        require(census.get(p,1)==p, ("not full",p))
        depth_here = p+1
        for a in range(1,p+1):
            z = a%p
            for q in range(depth_here):
                options = [n for n in (z,z+(p<<q)) if ways(n,p)%(2<<q)==0]
                require(len(options)==1,(p,a,q,"nonunique digit"))
                z, = options
            first = order(z-a)
            require(first==m+a,(p,a,z,first))
            positions += 1
            if p==8:
                sample.append([a,z,first])
    require((census[8],census[78],census[27],census[59])==(8,76,25,59),"examples")
    return dict(scope=[1,64],extra_bits=depth,words=words,responsive=fast,
                inactive=silent,powers=[1<<m for m in range(7)],positions=positions,
                eight_modulus=4096,eight_a_z_first_bit=sample,
                census_pairs=[[k,census[k]] for k in (8,78,27,59)],
                sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in (BASE,Path(__file__))})


if __name__=="__main__":
    data = run()
    where = OUT/"distances.json"
    if sys.argv[1:]==["--record"]:
        with where.open("x") as out:
            out.write(json.dumps(data,indent=2)+"\n")
    else:
        require(sys.argv[1:]==[] and json.loads(where.read_bytes())==data,"record changed")
    print(json.dumps(data))
