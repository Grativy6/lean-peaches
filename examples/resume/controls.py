"""Independent finite controls. Run next to the saved synthetic test files."""
from collections import defaultdict
from itertools import product
import json
from pathlib import Path

here=Path(__file__).resolve().parent
def need(x):
    if not x:
        raise ValueError("Control disagrees")


def clocks():
    # Enumerate even machines that continue after their first signal.
    total=0
    for m in range(1,6):
        outcomes=set()
        for tick in product(range(m),repeat=m):
            for signal in product((False,True),repeat=m):
                for seed in range(m):
                    seen=set()
                    total+=1
                    while seed not in seen:
                        seen.add(seed)
                        if signal[seed]:
                            outcomes.add(len(seen))
                            break
                        seed=tick[seed]
                    else:
                        outcomes.add(None)
        need(outcomes==set(range(1,m+1))|{None})
    print(total,"machines with specified starts, sizes 1..5. Exit in 1..m or never.")


def duplicate():
    total=0
    for jump in range(1,5):
        m=jump+1
        for increments in product(range(m),repeat=7):
            total+=1
            t=0
            tags=[0]
            for k in increments:
                t+=k
                tags.append(t%m)
            need(tuple((b-a)%m for a,b in zip(tags,tags[1:]))==increments)
        need(0%jump==jump%jump)
    print(total,"seven-delivery histories at maximum jumps 1..4. All decoded.")


def queries():
    # Compare actual dashboard counts, with no reliance on the Lean forecast function.
    primes=[n for n in range(2,100) if all(n%d for d in range(2,n))]
    def rank(n):
        return sum(p<=n for p in primes)
    def f(n):
        return rank(rank(n))
    need([f(i) for i in range(17,32)]==[4]*14+[5])
    sizes=[]
    for h in range(21):
        grouped=defaultdict(list)
        for n in range(17,31):
            grouped[tuple(f(n+i) for i in range(h+1))].append(n)
        sizes.append(len(grouped))
        need(len(grouped)==min(14,h+1))
        if h==1:
            need(sorted(grouped.values())==[list(range(17,30)),[30]])
    print("Number of future profiles for horizons 0..20", sizes)
    for c in range(1,15):
        for k in range(5):
            labels=2**k
            offset=0
            seen=set()
            while offset not in seen:
                seen.add(offset)
                if f(17+offset*c+c)!=4:
                    break
                offset=(offset+1)%labels
            else:
                need(c*labels<14)
                continue
            need(c*labels>=14)
            need(offset*c<14<=offset*c+c)
    print("All 70 cadence/bit pairs agree with the threshold.")


def graphs():
    """Walk the four tiny directed acyclic examples directly."""
    outcomes={}
    for name in ("left-before","right-before","left-after","right-after"):
        data=json.loads((here/"examples"/(name+".json")).read_bytes())
        g,r=data["graph"],data["result"]
        links={item["child"]:item["sources"] for item in g["links"]}
        need(set(g["roots"])=={"S1","S3"} and g["answers_match"])
        def trace(x,path=()):
            need(x not in path)
            if x in links:
                return set().union(*(trace(j,path+(x,)) for j in links[x]))
            return {x}
        a,b=trace("A"),trace("B")
        missing=(a|b)-set(g["roots"])
        common=a & b
        outcome="no" if common else "open" if missing else "yes"
        need(r["match"]=="yes" and r["second"]==outcome)
        need(r["overlap"]=={"no":"shared","yes":"distinct","open":"open"}[outcome])
        need(sorted(missing)==r["missing_nodes"] and sorted(common)==r["common_nodes"])
        outcomes[name]=r
    need(outcomes["left-before"]==outcomes["right-before"])
    need([outcomes[x+"-after"]["second"] for x in ("left","right")]==["no","yes"])
    print("Four evidence trails agree with the stored examples.")

if __name__=="__main__":
    clocks()
    duplicate()
    queries()
    graphs()
