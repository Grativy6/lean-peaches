"""Replay the 55 finite levels independently of the 148-leaf Lean proof.
Then recheck the finite tail charges for counting *additional* losses.
Run with no arguments to compare against the frozen receipt.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import sys
import parity
import parity_check

HERE = Path(__file__).resolve()
ROOT = parity.ARCHIVE.parent
FILES = ROOT/"frequency-verified"
OUTPUT = FILES/"plateau.json"
K = 1082027908414798
LEVEL = 55


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def forest():
    # Each symbol test covers all extensions of one input class. Compare
    # all eight lifts through bit 54, sufficient even at the moving cells.
    checks = Counter()
    trace = sha256()
    kinds = Counter()
    old, pending = {}, {0}
    drops = []
    levels = []
    for d in range(LEVEL+1):
        current = {}
        later = set()
        for a in sorted(pending):
            rows = list(parity.partition(a, d, K, 52))
            kinds[len(rows)] += 1
            trace.update(f"{d} {a} {rows}\n".encode())
            for b, e, m, L in rows:
                require(52 <= e <= 55 and b % (1<<52) == K, ("width", d, a))
                checks[parity_check.check_row(a,d,b,e,m,L)] += 1
            labels = []
            for lift in range(8):
                k = K+(lift<<52)
                values = [L for b,e,m,L in rows if k % (1<<e)==b]
                require(len(values)==1, ("gap or overlap", d, a, lift))
                labels.append(values[0])
            current[a] = labels
            # From level ten a skipped right address is >= 1024 and
            # too large for a zero left child by level 55. A skipped
            # small zero stays zero on its left. See PLATEAU.md.
            if d < 10 or max(labels)>=2 or (max(labels)==1 and a<=LEVEL*a.bit_count()):
                later.update([a, a+(1<<d)])
        for a,labels in sorted(old.items()):
            if a not in current:
                continue
            right = a+(1<<(d-1))
            losses = [1+L-l-r for L,l,r in zip(labels,current[a],current[right],strict=True)]
            if any(losses):
                require(losses==[2]*8, ("unequal splits",a,d,losses))
                drops.append([a,d-1,2])
        high = [a for a,x in current.items() if max(x)>=2]
        maximum = max(max(x) for x in current.values())
        levels.append([d,len(current),len(high),sum(a<1<<50 for a in high),maximum])
        pending,old = later,current
    require(drops==[[138,8,2],[99,54,2]], "unexpected loss")
    require(levels[-1][-2:]==[0,2], "unsafe terminal")
    return dict(verified_by="moment proposals, integer products and all eight lifts",
                inputs=[K,52], depths=[0,LEVEL], drops=drops,
                addresses_per_partition={str(n):v for n,v in sorted(kinds.items())},
                single=checks[1], double=checks[2], trace=trace.hexdigest(),
                columns=["depth","tested","possible L>=2","of which below 2^50","maximum L"],
                levels=levels,first_surviving_high_address=min(high))


def charges(table, frontier, prices):
    # Sum by a binary trie on the low bits, without a reversed-interval
    # sweep. The exact four-loss family gets its own check.
    tree = {}
    def mark(b,e,tag):
        require(0<=b<1<<e,"residue")
        node = tree
        for i in range(e):
            node = node.setdefault((b>>i)&1,{})
        node[tag] = node.get(tag,0)+1
    for b,e,a,d in table["losses"]:
        mark(b,e,"drop")
    for a,b,e,m,L in frontier["frontier"]:
        require(L==3,"frontier")
        mark(b,e,"high")
    mark(K,52,"family")
    mass = Counter()
    def walk(node,weight,loss=0,high=0,family=0):
        loss += node.get("drop",0)
        high += node.get("high",0)
        family += node.get("family",0)
        if 0 in node or 1 in node:
            for bit in (0,1):
                walk(node.get(bit,{}), weight/2,loss,high,family)
            return
        require(0<=loss<=2 and (loss==2)==bool(family),"other overlap")
        mass[str(loss)] += weight
        if high:
            mass["all_high"] += weight
            if not loss:
                mass["new_high"] += weight
    walk(tree,F(1))
    for key,amount in table["by_pairs"].items():
        require(mass[key]==F(amount),("histogram",key))
    require(mass["all_high"]==F(table["triple_mass"]),"frontier union")
    require(mass["new_high"]==F(prices["frontier"]),"new frontier")
    require(mass["2"]==F(1,2**52),"family")
    # All high cells count if the observation can change on an input
    # which already has a loss. Removing that overlap here is unsound.
    mass["any_late_upper"] = mass["all_high"]+F(prices["near"])+F(prices["far"])
    require(mass["any_late_upper"]<F(1251,10**21),"tail")
    require(mass["any_late_upper"]>F(1250,10**21),"undercharge control")
    return {k:str(z) for k,z in sorted(mass.items())}


def audit():
    sources = (HERE, Path(parity.__file__), Path(parity_check.__file__),
               FILES/"frequency.json", parity.ARCHIVE/"parity-classes.json", FILES/"tail-cover.json")
    result = forest()
    result["charges"] = charges(*(json.loads(p.read_bytes()) for p in sources[-3:]))
    result["sha256"] = {p.name:sha256(p.read_bytes()).hexdigest() for p in sources}
    return result


if __name__=="__main__":
    report = audit()
    if sys.argv[1:]==["--record"]:
        with OUTPUT.open("x") as f:
            f.write(json.dumps(report,indent=2)+"\n")
    else:
        require(sys.argv[1:]==[] and report==json.loads(OUTPUT.read_bytes()),"report changed")
    print(report["drops"],report["single"],report["double"],report["levels"][-6:])
    print(report["charges"]["any_late_upper"])
