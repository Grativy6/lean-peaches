"""Read a signed tangential speed record on one circle, offline.

Use arrays of [turn, report, error_bound] with exact rational strings
or integers. The angle is in [0,1). The slope cap is 4 per turn. Run
without arguments for controls including the 27 and 54 boundaries.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from itertools import pairwise
from pathlib import Path
import json


def rational(v):
    if type(v) not in (str,int):
        raise ValueError("Use integers or rational strings, such as '0.75' or '3/4'")
    return Q(v)


def read(raw):
    rows=json.loads(raw)
    if type(rows)!=list or not rows:
        raise ValueError("Supply a nonempty array")
    out=[]
    for row in rows:
        if type(row)!=list or len(row)!=3:
            raise ValueError("Expected [turn, report, error_bound]")
        x,y,e=map(rational,row)
        if x<0 or x>=1 or e<0:
            raise ValueError("Require turns in [0,1) and nonnegative errors")
        out.append((x,y,e))
    return out


def distance(x,p):
    a=(x-p)%1
    return min(a,1-a)


def evaluate(rows):
    def lower(x):
        return max(y-e-4*distance(x,p) for p,y,e in rows)
    for i,(p,y,e) in enumerate(rows):
        if lower(p)>y+e:
            return {"compatible":False,"violated_row_zero_based":i}
    # On each open piece only slopes ±4 occur. The upper envelope
    # is determined by its endpoint values and has at most one bend.
    ends=sorted({Q(0),Q(1)}|{x for p,y,e in rows for x in (p,(p+Q(1,2))%1)})
    points=set(ends)
    for l,r in pairwise(ends):
        t=(l+r)/2+(lower(l)-lower(r))/8
        if not l<=t<=r:
            raise ArithmeticError("switch outside its interval")
        points.add(t)
    vertices=[(p,lower(p)) for p in sorted(points)]
    mean=Q(0)
    for (l,a),(r,b) in pairwise(vertices):
        if abs(a-b)!=4*(r-l) or lower((l+r)/2)!=(a+b)/2:
            raise ArithmeticError("missed a switch")
        mean+=(a+b)*(r-l)/2
    m,z=min((y,x) for x,y in vertices)
    cost=sum(1/e**2 for _,_,e in rows) if all(e>0 for _,_,e in rows) else None
    return {"compatible":True,"minimum_mean":str(mean),"net_positive":mean>0,
            "lowest_speed":str(m),"lowest_turn":str(z),"positive_everywhere":m>0,
            "normalized_cost":str(cost) if cost is not None else "exact observation"}


def regular(n,e):
    return [[str(Q(2*i+1,2*n)),str(1-e),str(e)] for i in range(n)]


def controls():
    out={}
    for n in (3,6):
        for e in (Q(1,3),Q(5,16)):
            row=regular(n,e)
            ans=evaluate(read(json.dumps(row)))
            if (Q(ans["minimum_mean"])!=1-2*e-Q(1,n) or
                Q(ans["lowest_speed"])!=1-2*e-Q(2,n) or Q(ans["normalized_cost"])!=n/e**2):
                raise ArithmeticError("regular example")
            out[f"{n} probes at error {e}"]=ans
    for n in (1,2,3,5,6,11,12):
        for e in (Q(1,20),Q(1,3),Q(2,3),Q(5,4)):
            layout=read(json.dumps(regular(n,e)))
            for r in (Q(0),Q(1,17),Q(3,4)):
                ans=evaluate([((t+r)%1,y,d) for t,y,d in layout])
                if Q(ans["minimum_mean"])!=1-2*e-Q(1,n) or Q(ans["lowest_speed"])!=1-2*e-Q(2,n):
                    raise ArithmeticError("rotation")
    # Unequal powers and locations. Exercise wrap-around and repeated probes.
    for n in range(1,9):
        for k in range(19):
            row=[]
            for i in range(n):
                x=Q((7*i*i+3*k*i+k)%17,17)
                e=Q(1+(5*i+2*k)%8,12)
                row.append((x,1-e,e))
            ans=evaluate(row)
            # All switch candidates are multiples of 1/(8*12*17).
            # On that lattice each component of the mean is a trapezoid.
            scale=8*12*17
            # Measure in units of 1/scale. Linear periodic pieces have
            # exactly their periodic sample average when all kinks lie on the grid.
            rays=[(int(x*scale),int((y-e)*scale)) for x,y,e in row]
            edge=[max(y-4*min(abs(j-p),scale-abs(j-p)) for p,y in rays) for j in range(scale)]
            if Q(ans["minimum_mean"])!=Q(sum(edge),scale**2) or Q(ans["lowest_speed"])!=Q(min(edge),scale):
                raise ArithmeticError("unequal-power cross-check")
            if Q(ans["minimum_mean"])>Q(ans["normalized_cost"])/81-Q(1,3):
                raise ArithmeticError("net bound")
    if evaluate(read('[[0,1,0],[0,0,0]]'))["compatible"]:
        raise ArithmeticError("inconsistent")
    if evaluate(read('[[0,1,0]]'))["minimum_mean"]!="0":
        raise ArithmeticError("single exact reading")
    out.update({"rotated_regular":84,"unequal_layouts":152,"lattice_points":1632,
                "inconsistent_rejected":True,"exact_probe_checked":True})
    return out


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--record",type=Path)
    parser.add_argument("--export",choices=[3,6],type=int)
    args=parser.parse_args()
    if args.record and args.export:
        parser.error("Choose one option")
    if args.record:
        raw=args.record.read_bytes()
        output={"sha256":sha256(raw).hexdigest(),**evaluate(read(raw))}
    elif args.export:
        output=regular(args.export,Q(1,3))
    else:
        output=controls()
    print(json.dumps(output,indent=2))
