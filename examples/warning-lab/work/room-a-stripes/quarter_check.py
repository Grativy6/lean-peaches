"""Compare the factor-of-four extrapolation with the exact finite classes."""
import json,sys
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from frequency import RECORD

OUT=RECORD.with_name("stripe-subtree.json")


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def check():
    rows=json.loads(RECORD.read_bytes())["losses"]
    stripe=[z for z in rows if z[2]%128==10]
    distinct=set()
    layer={d:Fraction(0) for d in range(7,72)}
    for b,e,a,d in sorted(stripe,key=lambda z:z[1]):
        need(b%32 in (14,27),"outside stripe")
        need(d==7 or a%256==138,"wrong child")
        need(not any((b%2**i,i) in distinct for i in range(e+1)),"overlap")
        distinct.add((b,e))
        layer[d]+=Fraction(1,2**e)
    need(layer[7]==Fraction(3,64) and layer[8]==Fraction(1,128),"initial split")
    prediction=lambda d:Fraction(1,4**(d-5))
    need(all(layer[d]==prediction(d) for d in range(9,70)),"pattern")
    extra=sorted(z for z in stripe if z[3]==70 and z[1]<=76)
    need(extra==[[26589047229808068520014,75,138,70],
                 [45478513161286649374798,76,138,70]],"exception")
    actual=sum(layer[d] for d in range(7,70))
    naive=actual+prediction(70)*Fraction(4,3)
    need(naive==Fraction(23,384),"geometric sum")
    need(layer[70]==prediction(70)+Fraction(3,2**76),"break")
    need(actual+Fraction(1,2**76)>naive,"not a strict counterexample")
    return dict(count=len(stripe),initial=[str(layer[7]),str(layer[8])],successive=[9,69],
                predicted_next=str(prediction(70)),observed_next=str(layer[70]),
                extra=extra,naive=str(naive),through69=str(actual),through71=str(sum(layer.values())),
                delta=str(sum(layer.values())-naive),
                hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in (Path(__file__),RECORD)})


if __name__=="__main__":
    result=check()
    if sys.argv[1:]==["--record"]:
        with OUT.open('x') as f:
            f.write(json.dumps(result,indent=2)+"\n")
    else:
        need(sys.argv[1:]==[] and result==json.loads(OUT.read_bytes()),"changed input")
    print("PASS",result["count"],"disjoint classes. Rule holds at 9..69 and breaks at 70.")
