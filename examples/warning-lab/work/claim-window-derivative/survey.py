"""Reconstruct the graphs from ordinary integer rows, before reading the comparison tables."""
from collections import Counter, defaultdict
from math import comb, factorial, prod
from pathlib import Path
import argparse,json,re
HERE=Path(__file__).resolve().parent

def check(b,why):
    if not b:raise ValueError(why)

def valuation(x):
    check(x!=0,"zero has no finite order")
    return (x & -x).bit_length()-1

def total(n,k):
    return sum(comb(n,j) for j in range(k+1))

def scan(k,d):
    # Iterate S(n+1,k)=2S(n,k)-binom(n,k) through a whole period modulo 2^d.
    period=1<<(d+k.bit_length()-1)
    mask=(1<<d)-1
    s=1 & mask
    top=int(k==0)
    passed=[]
    for n in range(period):
        if not s:passed.append(n)
        if n<k+3 or n%65537==0:
            check(top==comb(n,k) and s==(total(n,k)&mask),"Pascal recurrence")
        s=(2*s-top)&mask
        if n+1>=k:top=top*(n+1)//(n+1-k) if n+1>k else 1
    check(s==1&mask,"wrap")
    for n in passed:check(total(n,k)&mask==0,"direct sum")
    return passed

def derivative(n,k):
    # Differentiate the product of j consecutive factors by leaving out one at a time.
    product=1
    answer=0
    for j in range(1,k+1):
        product*=n-j+1
        check(product>0,"use a representative above k")
        answer+=factorial(k)//factorial(j)*sum(product//(n-t) for t in range(j))
    return answer

def measure(k,d,b):
    rows=scan(k,d)
    p=k.bit_length()-1
    f=valuation(factorial(k))
    group=defaultdict(list)
    for n in rows:group[n%(1<<b)].append(n)
    def C(L):
        return len({n%(1<<L) for n in rows}) if L<=d+p else len(rows)<<(L-d-p)
    check(C(b)==len(group),"base")
    recovered={}
    for r,xs in sorted(group.items()):
        width=next(t-1 for t in range(b+1,d+p+2)
                   if t>d+p or len({n%(1<<t) for n in xs})>1)
        h=f+d-width
        v=valuation(total(r+(1<<b),k)-total(r,k))
        check(h+b==f+v,"local price")
        check(v<=d and total(r,k)%(1<<v)==0 and v<=2*(b-p),"stability")
        # Lift one arbitrary representative until even the unscaled
        # derivative at that integer can distinguish the claimed order.
        n=xs[0]+(1<<(d+p))
        for w in range(width, max(width,h+2)):
            if total(n,k)%(1<<(w-b+v+1)):n+=1<<w
            check(total(n,k)%(1<<(w-b+v+1))==0,"precision lift")
        check(valuation(derivative(n,k))==h,"derivative")
        recovered[r]=h
    lo,hi=min(recovered.values()),max(recovered.values())
    hist=Counter(recovered.values())
    check(lo==f-p and hist[lo]==1<<bin(k)[2:].count('0'),"binary zero law")
    for L in range(b,d+p+3):
        check(C(L)==sum(1<<max(0,L+h-f-d) for h in recovered.values()),"all counts")
    for h in range(lo,hi+1):
        t=f+d-h
        if t>b:check(2*C(t-1)+C(t+1)-3*C(t)==hist[h],"three widths")
    print(k,"swaps",d,"zeros",1<<(p+d),"rows",len(rows),"passes",
          "orders",lo,"to",hi,"profile",[hist[h] for h in range(lo,hi+1)],flush=True)
    return dict(fee=f,base=b,order=lo,height=hi,depth=d,rows=1<<(p+d),
                counts=[C(i) for i in range(p+d+2)],seeds=list(recovered.items()),
                values=[hist[h] for h in range(lo,hi+1)])

def run():
    data={str(k):measure(k,d,b) for k,d,b in [(14,12,8),(16,10,4),(46,17,13)]}
    prev=measure(46,16,13)
    check(prev["seeds"]==data["46"]["seeds"],"depth stability")
    for k in (14,46):
        row=data[str(k)]
        file=HERE/f"Seeds{k}.lean"
        p=next(x for x in [HERE/'prior'/file.name,HERE.parent/'claim-window-missing-words'/file.name] if x.is_file())
        pairs=[(int(a),int(b)) for a,b in re.findall(r"(?m)^  \((\d+),(\d+)\)",p.read_text())]
        check(pairs==[(r,h+row["base"]-row["fee"]) for r,h in row["seeds"]],"seed certificate")
    for k in (1,2,4,8,16,32,64):
        p=k.bit_length()-1
        for d in range(7):
            rows=scan(k,d)
            for L in range(p+d+1):
                check(len({n%(1<<L) for n in rows})==1<<min(L,p),"dyadic window")
    print("PASS seed identities, profiles, polynomial derivatives and dyadic windows")
    return (json.dumps(data,indent=1)+"\n").encode()

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write",action="store_true",help="Create the cells file once")
    out=cli.parse_args()
    data=run()
    dst=HERE/'cells.json'
    if out.write:
        with dst.open("xb") as f:f.write(data)
    check(dst.read_bytes()==data,"display data differs")
    print("PASS cells.json")
