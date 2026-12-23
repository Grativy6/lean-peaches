"""Upper cover for the fair-bit probability beyond depth 71.

Only finite calculations occur here. The necessary condition for a new
loss, the large-address estimate and the measure argument are in FREQUENCY.md.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json,sys
from parity import val,weight
from frequency import RECORD,STOP
from parity_check import require

HERE=Path(__file__).resolve().parent
OUT=RECORD.with_name("tail-cover.json")
LOG=16
CAP=115
BITS=200


@lru_cache(1<<17)
def inverse(z):
    unit=z>>val(z)
    return pow(unit,-1,1<<BITS)


def thresholds(a):
    r=a.bit_length()-1
    d=max(STOP,(a-1)//a.bit_count())
    alpha=min(j-2*val(a-j) for j in range(min(a,2*r+1)))
    t=min(CAP,d+alpha)
    # For j beyond this loop the coefficient floor is nonnegative.
    gamma=min([0]+[j.bit_count()+max(0,j//2-2)-val(a-j)
                   for j in range(2,2*r+8) if j!=a])
    return t,gamma


def cover(a):
    target,gamma=thresholds(a)
    extra=max(a,2*target).bit_length()-1
    require(target>=a.bit_length() and target+extra<BITS,("precision",a))
    def sample(k,p):
        z=0
        for j in range(min(p+extra,k+1)):
            if j==a:
                continue
            gap=a-j
            v=val(gap)
            if j-v<p:
                z+=weight(k,j)*(inverse(gap)%(1<<(p+v)))<<(extra-v)
        return z%(1<<(p+extra))
    rows=[]
    def visit(b,e):
        require(e<=64,("unfinished class",a,e))
        p=min(2*e+gamma,target)
        if p>-extra:
            first=sample(b,p)
            other=sample(b+2**e,p)
            if first or other:
                s=val(other-first)
                # A constant of smaller order excludes the whole class.
                # Otherwise the exactly linear reduction costs target-v bits.
                if val(first)>=s:
                    require(s<extra+p,"slope")
                    rows.append((b,e,p,s-extra))
                else:
                    rows.append((b,e,p,None))
                return
            if p==target:
                rows.append((b,e,p,target))
                return
        visit(b,e+1)
        visit(b+(1<<e),e+1)
    visit(0,1)
    visit(1,1)
    return target,rows


def decimal(q):
    with localcontext() as c:
        c.prec=50
        return str(Decimal(q.numerator)/Decimal(q.denominator))


def aggregate():
    trail=sha256()
    prices=Counter()
    visited=0
    max_input=0
    all_high=0
    for a in range(1,1<<LOG):
        t,rows=cover(a)
        trail.update(f"{a},{t}={rows}\n".encode())
        visited+=len(rows)
        for _,e,p,s in rows:
            max_input=max(e,max_input)
            if s is not None:
                prices[e+t-s]+=1
                if s==t:
                    all_high+=1
    first=json.loads(RECORD.read_bytes())
    require(first["through"]==STOP-1,"wrong boundary")
    observed=Fraction(first["any"])
    pending=Fraction(first["triple_uncovered"])
    near=sum(Fraction(n,1<<p) for p,n in prices.items())
    # For r>=16 the whole r-th block has mass <= 2*r*2^(-6*r).
    # The first term is 2^(-91), and successive ratios are below one half.
    far=Fraction(1,1<<90)
    upper=observed+pending+near+far
    return dict(convention="supremum of finite-depth cylinder frequencies",
        finite_depth=STOP-1,last_small_address=(1<<LOG)-1,
        target_cap=CAP,terminal_classes=visited,slope_classes=sum(prices.values())-all_high,
        flat_included=all_high,largest_width=max_input,prices={str(k):v for k,v in sorted(prices.items())},
        trace=trail.hexdigest(),lower=str(observed),frontier=str(pending),near=str(near),far=str(far),
        upper=str(upper),decimal_lower=decimal(observed),decimal_upper=decimal(upper),
        gap=decimal(upper-observed),
        inputs={p.name:sha256(p.read_bytes()).hexdigest() for p in
                (Path(__file__),HERE/'parity.py',HERE/'frequency.py',RECORD)})


if __name__=="__main__":
    data=aggregate()
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as out:out.write(json.dumps(data,indent=2)+"\n")
    else:
        require(sys.argv[1:]==[] and data==json.loads(OUT.read_bytes()),"report changed")
    print({k:v for k,v in data.items() if k not in ("inputs","prices")})
