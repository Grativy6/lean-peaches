"""Conditional fair-bit enclosures for the two-stripe heuristic.
Uses the earlier loss list and the written upper bound on new losses.
No assertion about natural density follows from a finite table alone.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json,sys

HERE=Path(__file__).resolve()
BASE=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes/frequency-verified"
FIRST=BASE/"frequency.json"
CAP=BASE/"tail-cover.json"
OUT=BASE/"stripe-rates.json"


def test(value,why):
    if not value:
        raise ArithmeticError(why)


def display(x,upper):
    # Round the scaled rational outwards, then format the resulting integer.
    scale=10**21
    units=(x.numerator*scale+upper*(x.denominator-1))//x.denominator
    with localcontext() as ctx:
        ctx.prec=36
        return format(Decimal(units)/Decimal(scale),".21f")


def report():
    first=json.loads(FIRST.read_bytes())
    bounds=json.loads(CAP.read_bytes())
    p=F(first["any"])
    total=F(bounds["upper"])
    gap=total-p
    test(p==F(bounds["lower"]) and 0<gap<F(125,10**20),"total")
    # Partition a union into disjoint low-bit words without bit reversal.
    words=set()
    for b,e,a,d in sorted(first["losses"],key=lambda row:row[1]):
        test(0<=b<1<<e and e>=5,"word")
        if not any((b%(1<<j),j) in words for j in range(5,e+1)):
            words.add((b,e))

    def conditional(b,e):
        return sum((F(1,1<<max(0,j-e)) for v,j in words
                    if (v-b)%(1<<min(e,j))==0),F(0))

    def interval(x,y):
        test(0<=x<=y<=1,"bounds")
        return dict(low=str(x),high=str(y),outward=[display(x,False),display(y,True)])

    w=[conditional(i,5) for i in range(32)]
    test(sum(w)==32*p,"missed residue")
    test(F(47,48)<w[14] and w[27]==F(15,16),"two-stripe fractions")
    test(conditional(59,7)==F(3,4) and F(11,12)<conditional(78,7),"holes")
    test(4*w[14]==3+conditional(78,7) and 4*w[27]==3+conditional(59,7),"common split")
    inside=(w[14]+w[27])/32
    outside=p-inside
    false=F(1,16)-inside
    # Place all the unobserved new mass on either side for extreme bounds.
    estimates={
        "precision":interval(16*inside,16*(inside+gap)),
        "recall":interval(inside/total,(inside+gap)/total),
        "outside_rate":interval(outside*F(16,15),(outside+gap)*F(16,15)),
        "unconditional_false_positive":interval(false-gap,false),
        "unconditional_false_negative":interval(outside,outside+gap),
        "unconditional_disagreement":interval(outside+false-gap,outside+false+gap),
    }
    cells={f"{b} mod {1<<e}":interval(conditional(b,e),min(1,conditional(b,e)+(1<<e)*gap))
           for e,B in ((5,range(32)),(7,(59,78))) for b in B}
    return dict(convention="fair bits. Low and high are inclusive bounds, using the written tail estimate.",
                depth=first["through"],disjoint_words=len(words),rates=estimates,
                conditional=cells,sha256={z.name:sha256(z.read_bytes()).hexdigest()
                                         for z in (HERE,FIRST,CAP)})


if __name__=="__main__":
    data=report()
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as out:
            out.write(json.dumps(data,indent=2)+"\n")
    else:
        test(sys.argv[1:]==[] and data==json.loads(OUT.read_bytes()),"replay")
    print("Disjoint words",data["disjoint_words"])
    for k,v in data["rates"].items():
        print(k,*v["outward"])
    for k in ("14 mod 32","27 mod 32","59 mod 128","78 mod 128","29 mod 32","20 mod 32"):
        print(k,*data["conditional"][k]["outward"])
