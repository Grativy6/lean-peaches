"""Read the emitted Lean tree, independently reconstruct complete integer
polynomials for each distinct cutoff, and check the lower-bound data.
No imports from the discovery code. Arithmetic is exact with no precision cap.
"""
from functools import cache
import hashlib
import json
from math import comb
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
RECEIPT = HERE.parents[1]/"receipt-archives/2026-12-22-room-a-stripes/exact-count.json"
SOURCE = HERE/"ExampleTree.lean"
K = 1082027908414798


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def decode():
    definitions = {}
    for name,expr in re.findall(r"^def (part\w+) : Cover := (.*?)\ntheorem",SOURCE.read_text(),re.S|re.M):
        tokens = iter(re.findall(r"\.fork|\.leaf|part\w+|\d+",expr))
        def parse():
            t = next(tokens)
            if t==".leaf":
                return tuple(int(next(tokens)) for _ in range(5))
            if t==".fork":
                return (parse(),parse())
            return definitions[t]
        definitions[name] = parse()
        require(next(tokens,None) is None,name)
    return definitions["part0d0"]


@cache
def polynomials(c):
    # First multiply all (X-j). Then omit each factor in turn by exact
    # synthetic division and add the resulting polynomials with their weights.
    base = [1]
    for j in range(c+1):
        base = [a-j*b for a,b in zip([0]+base,base+[0],strict=True)]
    out = [0]*(c+1)
    for i in range(c+1):
        q = [0]*(c+1)
        q[c] = base[c+1]
        for h in range(c-1,-1,-1):
            q[h] = base[h+1]+i*q[h+1]
        require(base[0]+i*q[0]==0,("nonzero remainder",c,i))
        w = pow(-2,i)*comb(K,i)
        out = [x+w*y for x,y in zip(out,q,strict=True)]
    return base,out


def value(p,x):
    total = 0
    for b in reversed(p):
        total = total*x+b
    return total


def translate(p,a,d):
    # Independent binomial expansion. Keep *every* coefficient.
    return [sum(p[i]*comb(i,j)*a**(i-j) for i in range(j,len(p))) << (d*j)
            for j in range(len(p))]


def order(p):
    return min((x&-x).bit_length()-1 for x in p if x)


def leaf(a,d,row):
    c,v,code,H,x=row
    require(0<=a<1<<d and d<=H and K<1<<H and 0<=c<=K and c<a+(1<<d),"range")
    base,p=polynomials(c)
    B=translate(base,a,d)
    Q=translate(p,a,d)
    content=order(B)
    require(order(Q)==v,"content")
    survivors=[j for j,t in enumerate(Q) if (t>>v)&1]
    require(survivors=={0:[0],1:[1],2:[0,1]}[code],"degree")
    require(v+H+int(code!=0)*(H-d)<=content+c,"tail")
    if code!=0:
        require(0<=x<1<<H and x%(1<<d)==a and not c<x<=K,"collision")
        require(value(p,x)%(1<<(v+H-d))==0,"root residue")
    total=1+(K-a)//(1<<d)
    early=1+(c-a)//(1<<d)
    require(early in (0,1),"multiple early indices")
    return [a,d,c,v,code,H,x,early,total,total-early+int(code!=0)]


def audit():
    rows = []
    def walk(a,d,tree):
        if len(tree)==5:
            rows.append(leaf(a,d,tree))
        else:
            walk(a,d+1,tree[0])
            walk(a+(1<<d),d+1,tree[1])
    walk(0,0,decode())
    require(len(rows)==148,"leaf total")
    require(sum(1<<(55-r[1]) for r in rows)==1<<55,"partition")
    require(sum(r[-2] for r in rows)==K+1,"index total")
    require(sum(r[-1] for r in rows)==K-4,"lower bound")
    test = next(r for r in rows if r[4]!=0)
    try:
        # Enter a future pole as an alleged previously reserved address.
        leaf(test[0],test[1],test[2:6]+[test[0]+(1<<test[1])])
    except ArithmeticError as exc:
        require(str(exc)=="collision","unexpected rejection")
    else:
        raise ArithmeticError("accepted collision")
    return dict(k=K,certifiedLower=K-4,regions=len(rows),linear=sum(r[4]!=0 for r in rows),
                early=sum(r[7] for r in rows),largestCutoff=max(r[2] for r in rows),
                largestDepth=max(r[5] for r in rows),collisionTest="rejected",
                deviations=[r[:2]+[r[-1]-r[-2]] for r in rows if r[-1]!=r[-2]],
                columns=["centre","depth","cutoff","order","code","finalDepth","oldAddress",
                         "earlyIndices","indices","certifiedRoots"],
                rows=rows,sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                                  for p in (SOURCE,Path(__file__))})


if __name__=="__main__":
    result=audit()
    if sys.argv[1:]==["--record"]:
        with RECEIPT.open("x") as out:
            out.write(json.dumps(result,separators=(",",":"))+"\n")
    else:
        require(sys.argv[1:]==[] and result==json.loads(RECEIPT.read_bytes()),"changed audit")
    print({k:v for k,v in result.items() if k not in ("rows","sha256","columns")})
