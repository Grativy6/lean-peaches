"""Check any finite layout of the three-ring test in normalized units.

Each ring gives [turn, twice_error] pairs. Supply rational strings or
integers. Turn zero is the seam and one full revolution has length one.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from itertools import pairwise
from pathlib import Path
import json

# Bounds proved in Deficits.lean. The labels describe the flank.
GAPS={"outer":(Q(".197107857"),Q(".197107858")),
      "inner":(Q(".272504292"),Q(".272504293"))}
SPANS={"middle":Q(".063058901"),"outer":Q(".065083438"),"inner":Q(".140479873")}


def unique(pairs):
    data={}
    for k,v in pairs:
        if k in data:
            raise ValueError("Repeated field "+k)
        data[k]=v
    return data


def rational(x):
    if type(x) not in (str,int):
        raise ValueError("Use exact rational strings or integers")
    return Q(x)


def parse(raw):
    board=json.loads(raw.decode("utf8"),object_pairs_hook=unique)
    if not isinstance(board,dict) or set(board)!=set(SPANS):
        raise ValueError("Supply exactly inner, middle, outer")
    layout={}
    for name,row in board.items():
        if not isinstance(row,list):
            raise ValueError("Expected a list of pairs")
        values=[]
        for entry in row:
            if not isinstance(entry,list) or len(entry)!=2:
                raise ValueError("A probe needs [turn, twice_error]")
            t,a=map(rational,entry)
            if not (0<=t<1 and a>0):
                raise ValueError("Require a turn in [0,1) and a positive twice_error")
            values.append((t,a))
        layout[name]=values
    return layout


def layout(n=29,shift=Q(1,2),widths=SPANS):
    return {name:[(((j+(shift if name=="middle" else 0))/Q(n))%1,widths[name])
                  for j in range(n)] for name in SPANS}


def distance(t,u):
    r=(t-u)%1
    return min(r,1-r)


def loss(ring,t):
    return min(a+4*distance(p,t) for p,a in ring)


def switches(ring):
    """Between consecutive centres/antipodes all cones are affine.
    The lower envelope there has at most two slopes, -4 and +4."""
    ends=sorted({Q(0),Q(1)}|{x for p,_ in ring for x in (p,(p+Q(1,2))%1)})
    points=set(ends)
    for l,r in pairwise(ends):
        a,b=loss(ring,l),loss(ring,r)
        # If the envelope has just one slope the new point is an endpoint.
        cross=(l+r)/2+(b-a)/8
        if not l<=cross<=r:
            raise ArithmeticError("Impossible turn interval")
        points.add(cross)
    return points


def compare(mid,side,gap):
    if not mid or not side:
        return {"status":"missing trace"}
    points=switches(mid)|switches(side)
    worst,t=max((loss(mid,z)+loss(side,z),-z) for z in points)
    lo,hi=gap
    # Both proved bounds for the true gap are strict.
    status="protected" if worst<=lo else "can tie" if worst>=hi else "gap interval unresolved"
    return {"status":status,"worst_turn":str(-t),"worst_loss":str(worst),
            "margin_lower":str(lo-worst),"margin_upper":str(hi-worst)}


def evaluate(data):
    answers={f:compare(data["middle"],data[f],g) for f,g in GAPS.items()}
    total=sum(4/a**2 for row in data.values() for _,a in row)
    states={a["status"] for a in answers.values()}
    state=("protected" if states=={"protected"} else
           "can tie" if states&{"missing trace","can tie"} else "gap interval unresolved")
    return {"scope":"t=3, radii 1/2/3, reference vortex versus allowed profiles, four per turn",
            "status":state,"probes":sum(map(len,data.values())),"normalized_cost":str(total),
            "comparisons":answers}


def main():
    p=ArgumentParser(description=__doc__)
    group=p.add_mutually_exclusive_group()
    group.add_argument("--aligned",action="store_true")
    group.add_argument("--layout",type=Path)
    p.add_argument("--export",action="store_true",help="print the input layout as JSON")
    args=p.parse_args()
    try:
        raw=args.layout.read_bytes() if args.layout else None
        data=parse(raw) if raw is not None else layout(shift=Q(0) if args.aligned else Q(1,2))
        if args.export:
            print(json.dumps(data,default=str,indent=2))
            return
        out=evaluate(data)
        if raw is not None:
            out["source_sha256"]=sha256(raw).hexdigest()
        print(json.dumps(out,indent=2))
    except (OSError,ValueError,ZeroDivisionError) as e:
        p.error(str(e))


if __name__=="__main__":
    main()
