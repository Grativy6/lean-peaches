"""Independent counts with ordinary residues. No packed base-1024 arithmetic."""
from math import prod,isqrt
from pathlib import Path
import csv
import json

PRIMES = [2,3,5,7,11,13,17,19,23,29,31,37,41]


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def sliding(w,qs):
    """Maximum eligible columns over every start modulo the product."""
    m=prod(qs)
    allowed=bytearray([1])*m
    for q in qs:
        for j in range(3):
            allowed[(-j*w)%q::q]=bytes(m//q)
    times,rem=divmod(w,m)
    current=times*sum(allowed)+sum(allowed[:rem])
    maximum=current
    witness=0
    for s in range(m-1):
        current+=allowed[(s+w)%m]-allowed[s]
        if current>maximum:
            maximum=current
            witness=s+1
    # Direct enumeration at the maximizing residue.
    brute=sum(all((witness+i+j*w)%q for q in qs for j in range(3)) for i in range(w))
    if brute!=maximum:
        raise ValueError("Sliding control failed")
    return maximum,witness


def sieve(w):
    """Index all candidates in the first w positions after the first hit.
    For each modulus, try every translation compatible with offset zero."""
    current=[(1<<w)-1]
    counts=[]
    for q in PRIMES:
        rows=[]
        for a in range(q):
            mask=sum(1<<j for j in range(w) if
                     (a+j)%q and (a+j+w)%q and (a+j+w+w)%q)
            if mask&1:
                rows.append(mask)
        next_rows=[]
        best=0
        for x in current:
            for mask in rows:
                y=x&mask
                size=y.bit_count()
                best=max(best,size)
                if size>=42:
                    next_rows.append(y)
        counts.append((q,best,len(next_rows)))
        if not next_rows:
            return counts
        current=next_rows
    raise ValueError("Unresolved width "+str(w))


def candidate():
    offsets=[0,22,24,52,60,78,82,94,112,118,130,132,144,154,160,192,210,228,232,234,244,250,262,264,270,280,288,294,300,322,354,358,372,418,430,432,438,468,484,490,508,522]
    levels=[]
    for w,hits in [(630,offsets),(42,[0,10,12,22,30,40]),(6,[0])]:
        positions=[k*w+i for k in range(3) for i in hits]
        if len(set(positions))!=3*len(hits) or max(hits)>=w or min(hits)!=0:
            raise ValueError("Bad layout")
        holes={}
        for p in range(2,len(positions)+1):
            if prime(p):
                holes[p]=min(set(range(p))-{i%p for i in positions})
        levels.append(dict(width=w,offsets=hits,omitted_prime_residues=holes))
    return levels


def main():
    if any(Path(p).exists() for p in ("windows.csv","branches.json","offsets.json")):
        raise SystemExit("Please run in a new output directory")
    first=[]
    for w in range(18,421,6):
        if all(prime(x+w) for x in (17,19,23,29,31,37)):
            raise ValueError("Early case "+str(w))
        qs=([2,3,5,7,11,17] if w==390 else PRIMES[:6] if w in (330,360,420)
            else PRIMES[:5] if w in (30,210,270,300,378) else PRIMES[:4])
        k,a=sliding(w,qs)
        cap=6 if w<42 or w in (48,54) else 7 if w==42 else 60 if w==420 else 42
        if k>=cap:
            raise ValueError((w,k))
        first.append([w," ".join(map(str,qs)),prod(qs),k,a,cap])
    with open("windows.csv","x",newline="") as f:
        x=csv.writer(f)
        x.writerow(["width","divisors","period","maximum_slots","example_start_residue","strict_limit"])
        x.writerows(first)
    print("First test:",len(first),"widths.")
    for w in [390,420]:
        for qs in [PRIMES[:6],PRIMES[:7]]:
            print(w,qs,sliding(w,qs))
    tail={}
    for w in range(420,630,6):
        if all(prime(x+w) for x in (41,43,47,53,59,61,67)):
            raise ValueError("Early case "+str(w))
        tail[w]=sieve(w)
    print("Second test:",len(tail),"widths. Width 420:",tail[420])
    print("At divisor 41:",[w for w,x in tail.items() if x[-1][0]==41])
    Path("branches.json").write_text(json.dumps(tail,indent=1)+"\n")
    Path("offsets.json").write_text(json.dumps(candidate(),indent=2)+"\n")
    print("The three example offset lists miss a residue for every tested prime.")


if __name__=="__main__":
    main()
