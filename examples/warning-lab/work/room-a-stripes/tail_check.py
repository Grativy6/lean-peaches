"""Check the finite tail cover by clearing denominators with an LCM.
The proposed addresses and classes are shared. No modular inverses or
recursive binomial weights are used to verify the claimed decisions.
"""
import json,sys
from math import lcm,comb
from hashlib import sha256
from fractions import Fraction
from pathlib import Path
from functools import lru_cache
import tail_cover as proposal
from parity import ARCHIVE

RECORD=proposal.OUT.with_name("tail-check.json")


def check(ok,msg):
    if not ok:
        raise ValueError(msg)


def order(x):
    if x==0:
        return None
    return (abs(x)&-abs(x)).bit_length()-1


@lru_cache(2048)
def direct_weight(k,j):
    return (-2)**j*comb(k,j)


def bounds(a):
    h=sum(int(b) for b in bin(a)[2:])
    d=max(72,(a+h-1)//h-1)
    # For j>=a or j>2*floor(log a), j-2*order(a-j)>=0.
    alpha=0
    for j in range(min(a,32)):
        alpha=min(alpha,j-2*order(a-j))
    t=min(115,d+alpha)
    # j>=40 has floor(j/2)-1 >= log2(max(a,j)) for all a below 65536.
    floor=0
    for j in range(2,40):
        factorial_order=sum(order(i) for i in range(1,j+1))
        floor=min(floor,j-factorial_order+max(0,j//2-2)-order(a-j)) if a!=j else floor
    return t,floor


def direct(a,b,e,p):
    # The first neglected j is at least p+16. Since j<=230 here and
    # a<65536, every omitted term has value divisible by 2^p.
    last=min(p+15,b+(1<<e))
    pairs=[(i,a-i) for i in range(last+1) if i!=a]
    D=lcm(*(abs(z) for i,z in pairs))
    f=g=0
    for j,z in pairs:
        f+=(D//z)*direct_weight(b,j)
        g+=(D//z)*direct_weight(b+(1<<e),j)
    vD=order(D)
    u=p if not f else min(p,order(f)-vD)
    v=p if f==g else min(p,order(g-f)-vD)
    if u<v:
        return None
    return v


def audit():
    expected=json.loads(proposal.OUT.read_bytes())
    near=Fraction(0)
    count=remaining=0
    for a in range(1,65536):
        t,floor=bounds(a)
        need,rows=proposal.cover(a)
        check(need==t,(a,"target"))
        intervals=[]
        for b,e,p,v in rows:
            check(1<=e<=16 and 0<=b<1<<e,("class",a,b,e))
            prefix=int(format(b,'016b')[::-1],2)
            intervals.append((prefix,prefix+(1<<(16-e))))
            check(p<=min(2*e+floor,t) and p>=-15,(a,"invalid precision"))
            got=direct(a,b,e,p)
            check(got==v and (v is None or v<p),("result",a,b,e,p,v,got))
            count+=1
            if v is not None:
                near+=Fraction(1,1<<(e+t-v))
                remaining+=1
        end=0
        for u,z in sorted(intervals):
            check(u==end,(a,"overlap or gap"))
            end=z
        check(end==65536,(a,"short cover"))
    check(near==Fraction(expected["near"]) and count==expected["terminal_classes"],"incorrect mass")
    # Repeat the overlap calculation with low-bit prefix filtering,
    # independently of the reversed-interval sweep.
    source=proposal.RECORD
    events=json.loads(source.read_bytes())
    def mass(rows):
        marked=set()
        total=Fraction(0)
        for b,e,*_ in sorted(rows,key=lambda z:z[1]):
            if any((b%(1<<i),i) in marked for i in range(e+1)):
                continue
            marked.add((b,e))
            total+=Fraction(1,1<<e)
        return total
    first=mass(events["losses"])
    high=json.loads((ARCHIVE/"parity-classes.json").read_bytes())["frontier"]
    both=mass(events["losses"]+[[b,e] for a,b,e,m,L in high])
    check(first==Fraction(expected["lower"]) and both-first==Fraction(expected["frontier"]),"union")
    upper=both+near+Fraction(1,1<<90)
    check(upper==Fraction(expected["upper"]),"total")
    return dict(method="LCM and direct binomial coefficients, interval covers and exact prefix union",
                checked=count,possible=remaining,verified_lower=str(first),verified_upper=str(upper),
                inputs={p.name:sha256(p.read_bytes()).hexdigest() for p in
                        (source,ARCHIVE/"parity-classes.json",proposal.OUT,
                        Path(__file__),Path(proposal.__file__))})


if __name__=="__main__":
    data=audit()
    if sys.argv[1:]==["--record"]:
        with RECORD.open("x") as out:out.write(json.dumps(data,indent=2)+"\n")
    else:
        check(sys.argv[1:]==[] and data==json.loads(RECORD.read_bytes()),"wrong record")
    print({k:v for k,v in data.items() if k!="inputs"})
