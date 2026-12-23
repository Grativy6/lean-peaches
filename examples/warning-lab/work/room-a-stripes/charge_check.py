"""Sum finite losses with multiplicity and bound what may still arrive.
The proof obligations behind the input tables are listed in FLOW.md.
Large exponents are checked by integer comparison and never expanded.
"""
from decimal import Decimal,localcontext
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json,sys

HERE=Path(__file__).resolve()
ARCHIVE=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes"
DATA=ARCHIVE/"frequency-verified"
OUT=ARCHIVE/"charge.json"


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def dec(x):
    with localcontext() as ctx:
        ctx.prec=48
        return str(Decimal(x.numerator)/x.denominator)


def test_algebra():
    # Try every formal split in this bounded box, including ones that
    # may never occur among binomial polynomials.
    cases=0
    for parent in range(33):
        for left in range(parent+1):
            for right in range(1,parent+2-left):
                lost=1+parent-left-right
                if lost==1:
                    continue
                for t in range(1,36):
                    pay=max(0,parent-t)+(parent>=t and left==0)
                    use=max(0,left-t)+max(0,right-t)+max(0,lost+1-t)
                    need(use<=pay,("threshold",parent,left,right,t))
                for small in (False,True):
                    cap=1 if small else 2
                    use=lost+2*max(0,left-cap)+2*max(0,right-2)
                    pay=2*max(0,parent-cap)+2*(not small and parent>=2 and left==0)
                    need(use<=pay,("absolute charge",parent,left,right,small))
                cases+=1
    # The no-single and positive-right conditions each do work.
    need((1+1-0-1)>2*max(0,1-2),"unit control")
    need((1+1-0-0)>2*max(0,1-2),"empty-right control")
    return cases


def result():
    files=[DATA/"frequency.json",DATA/"tail-cover.json",DATA/"tail-check.json",
           ARCHIVE/"parity-verified/parity-classes.json",ARCHIVE/"fresh-pair.json",
           ARCHIVE/"FreshAudit.json",HERE]
    table,cost,other,parity,lifts,guard=(json.loads(p.read_bytes()) for p in files[:-1])
    need(table["through"]==71,"wrong frontier")
    mean=sum(F(2,1<<e) for b,e,a,d in table["losses"])
    by_pairs=sum(2*int(pairs)*F(mass) for pairs,mass in table["by_pairs"].items())
    need(mean==by_pairs==2*(F(table["any"])+F(1,1<<52)),"overlap")
    need(table["first_overlaps"]==[[1082027908414798,52,99,54,138,8]],"family")
    pending=sum(F(max(0,L-2),1<<e) for a,b,e,m,L in parity["frontier"])
    need(len(parity["frontier"])==114 and pending==F(table["triple_mass"]),"triple sum")
    near=sum(F(v,1<<int(bits)) for bits,v in cost["prices"].items())
    need(near==F(cost["near"]) and F(cost["upper"])==F(other["verified_upper"]),"address bound")
    far=F(1,1<<90)
    need(far==F(cost["far"]),"far")
    tail=2*(pending+near+far)
    bonus=F(0)
    for address,depth,e in [(130,72,72),(259,136,135)]:
        [row]=[x for x in lifts["rows"] if x["address"]==address]
        need(row['depth']==depth and row['bits']==e,("wrong parameters",row))
        need("Stripes.Frequency.drop"+str(address) in guard["axioms"],"missing theorem")
        bonus+=F(2,1<<e)
    low,high=mean+bonus,mean+tail
    need(F("0.12378062445495029045")<low<high<F("0.12378062445495029296"),"rounding")
    need(high-low < F(2501,10**21),"gap")
    r=72
    width=(1<<64)+8*r
    first=((1<<r)-1)//3
    need(first==1574122160956548404565 and (1<<r)==3*first+1,"first boundary")
    need(2*first-3*r>r+width*(2*r),"coefficient order")
    need(2*(2*r)<1<<(7*r-495),"geometric charge")
    height=6
    steps=[]
    for t in (7,8,9):
        height=((1<<height)-1)//t
        steps.append([t,height])
    need(steps==[[7,9],[8,63],[9,1024819115206086200]],"growth")
    return dict(scope="Finite exact fractions with the written moment and covering bounds. Does not validate the universal parity or ordinary-limit claims.",
                transitions=test_algebra(),mean_to_71=str(mean),triple_sum=str(pending),
                near=str(near),far=str(far),extra_lower=str(bonus),extra_upper=str(tail),
                lower=str(low),upper=str(high),decimal_low=dec(low),decimal_high=dec(high),
                gap=dec(high-low),first_possible_depth=first,odd_exponent_floor=2**64+495,
                ceilings=steps,sha256={str(p.relative_to(HERE.parents[2])):sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=="__main__":
    report=result()
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as f:
            f.write(json.dumps(report,indent=2)+"\n")
    else:
        need(sys.argv[1:]==[] and report==json.loads(OUT.read_bytes()),"record changed")
    print({k:v for k,v in report.items() if k in ("transitions","decimal_low","decimal_high","gap","first_possible_depth","odd_exponent_floor")})
