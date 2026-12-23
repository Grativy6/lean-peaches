"""Close the small depths where the right address is not ruled out by size.
In particular L=2 with two zero children would cost three at a split.
Use one combined partition for all three symbols at each address.
"""
import json
import sys
from hashlib import sha256
from pathlib import Path
from parity import determine,ARCHIVE
from parity_check import require,check_row


def visit(a,d,b=0,e=0):
    require(e<40,"unresolved shallow split")
    pts=[(a,d),(a,d+1),(a+2**d,d+1)]
    data=[determine(u,v,b,e) for u,v in pts]
    if None in data:
        yield from visit(a,d,b,e+1)
        yield from visit(a,d,b+(1<<e),e+1)
        return
    for (x,h),(mu,L) in zip(pts,data,strict=True):
        check_row(x,h,b,e,mu,L)
    parent,left,right=(r[1] for r in data)
    drop=1+parent-left-right
    require(drop in (0,2) and max(parent,left,right)<=3,(a,d,b,e,data))
    yield (a,d,b,e,parent,left,right,drop)


def run():
    trace=sha256()
    counts=[]
    for d in range(6):
        size=0
        lost=0
        for a in range(2**d):
            rows=list(visit(a,d))
            high=max(t[3] for t in rows)
            require(sum(2**(high-t[3]) for t in rows)==2**high,"cover")
            size+=len(rows)
            lost+=sum(1 for t in rows if t[-1])
            trace.update(str(rows).encode())
        counts.append([d,size,lost])
    src=Path(__file__).resolve()
    return dict(counts=counts,trace=trace.hexdigest(),
                sha256={f.name:sha256(f.read_bytes()).hexdigest()
                        for f in (src,src.with_name("parity.py"),src.with_name("parity_check.py"))})


if __name__=="__main__":
    r=run()
    file=ARCHIVE/"parity-shallow.json"
    if sys.argv[1:]==["--record"]:
        with file.open("x") as f:f.write(json.dumps(r,indent=2)+"\n")
    else:
        require(sys.argv[1:]==[] and r==json.loads(file.read_bytes()),"different record")
    print("depth, joint classes, nonzero losses",r["counts"])
