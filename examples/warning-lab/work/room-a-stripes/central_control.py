"""Control for the missing quadratic correction when b = 0 and j = 1."""
from math import comb
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import sys,json

HERE=Path(__file__).resolve()
OUT=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes/central-control.json"


def order(z):
    if z==0:
        raise ValueError("zero")
    return (z&-z).bit_length()-1


def check():
    rows=[]
    for m in range(1,9):
        for t in (1,3,5):
            B=t<<m
            A=2*B+1
            value=sum((F((-2)**i*comb(B,i),A-i) for i in range(B+1)),F())
            central=sum(comb(A,i) for i in range(B+1))
            exact=F(central*(-1)**B,A*comb(2*B,B))
            measured=order(value.numerator)-order(value.denominator)
            if not (central==1<<(A-1) and value==exact and measured==A-1-B.bit_count()):
                raise ArithmeticError((A,B))
            rows.append([m,t,A,B,measured])
    return dict(columns=["m","t","address","allowance","measured order"],
                rows=rows,sha256=sha256(HERE.read_bytes()).hexdigest())


if __name__=="__main__":
    ans=check()
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as f:
            f.write(json.dumps(ans,indent=2)+"\n")
    elif sys.argv[1:] or ans!=json.loads(OUT.read_bytes()):
        raise ArithmeticError("replay")
    print(len(ans["rows"]),"central controls. Last",ans["rows"][-1])
