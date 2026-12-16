"""One common base for every single-name withdrawal. Python 3.10+, no network."""
from argparse import ArgumentParser
from functools import reduce
from itertools import combinations
from math import gcd,lcm
import json


def residue(x,m):
    return x%m if m else x


def join(left,right):
    if not left or not right:
        return left or right
    a,g=left
    b,h=right
    k=gcd(g,h,abs(a-b))
    return residue(a,k),k


def record(xs):
    return reduce(join,((x,0) for x in xs),None)


def profile(xs):
    """The ordered positions are names. Build all leave-one-out records with two passes."""
    starts=[None]
    for x in xs:
        starts.append(join(starts[-1],(x,0)))
    ends=None
    result=[]
    for i in reversed(range(len(xs))):
        result.append(join(starts[i],ends))
        ends=join((xs[i],0),ends)
    return starts[-1],result[::-1]


def common(xs,base,periods,i,j):
    """Encode using any two positions and the stated period information."""
    if not 0<=i<len(xs) or not 0<=j<len(xs) or i==j:
        raise ValueError("Use two different source positions")
    if xs[i]>xs[j]:
        i,j=j,i
    _,g=base
    if not g:
        return xs[i]
    a,b=periods[i]//g,periods[j]//g
    if a==0:
        t=1
    elif a==1:
        t=0
    else:
        t=b*pow(b,-1,a)
    assert residue(t,a)==residue(1,a) and residue(t,b)==0
    return xs[i]+t*(xs[j]-xs[i])


def encode(values,i=0,j=1):
    xs=tuple(values)
    if len(xs)<3 or any(type(x) is not int or x<0 for x in xs):
        raise ValueError("Use at least three named natural values")
    base,after=profile(xs)
    b,g=base
    periods=[p for _,p in after]
    H=lcm(*periods)
    z=residue(common(xs,base,periods,i,j),H)
    if g:
        assert z%g==b
        k=z//g
        size=H//g if H else None
    else:
        k=0
        size=1
    return {"before":base,"periods":periods,"label":k,"labels_needed":size}


def decode(packet):
    """Recover only the arithmetic records. No access to original values."""
    b,g=packet["before"]
    z=b+g*packet["label"]
    return [(residue(z,p),p) for p in packet["periods"]]


def decision(row,m):
    if row is None:
        return "empty"
    a,g=row
    return "open" if g%m else a%m


def minimum_rows(xs):
    """Small original-row control. The same sublist must survive every possible removal."""
    if len(xs)>15:
        raise ValueError("The optional subset demonstration covers up to fifteen rows")
    ids=range(len(xs))
    def keep(sub):
        return [record(xs[i] for i in sub if i!=gone) for gone in [None,*ids]]
    full=keep(ids)
    now=later=None
    for k in range(len(xs)+1):
        for choice in combinations(ids,k):
            sub=keep(choice)
            if now is None and sub[0]==full[0]:
                now=list(choice)
            if sub==full:
                later=list(choice)
                return {"today":now,"before_and_after":later}
    raise AssertionError("The full list must work")


def example(xs,m):
    packet=encode(xs)
    b,g=packet["before"]
    z=b+g*packet["label"]
    after=decode(packet)
    assert profile(xs)[1]==after
    valid=[i for i,p in enumerate(packet["periods"]) if p==g]
    result={"inputs":xs,"record":packet,"shared_number":z,
            "original_positions_that_also_work":valid,"after":after,
            "modulus":m,"decisions_after":[decision(a,m) for a in after]}
    if len(xs)<=12:
        result["smallest_original_position_sets"]=minimum_rows(xs)
    return result


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("values",type=int,nargs="*",default=[0,2,5])
    p.add_argument("--modulus",type=int,default=3)
    args=p.parse_args()
    if not __debug__ or args.modulus<1:
        p.error("Use a positive modulus and enable assertions")
    try:
        print(json.dumps(example(args.values,args.modulus),indent=2))
    except ValueError as exc:
        p.error(str(exc))
