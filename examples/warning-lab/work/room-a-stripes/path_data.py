"""Compare actual full-polynomial indices with the independent
cleared product at every displayed address. Regenerate the embedded data.
"""
from hashlib import sha256
from pathlib import Path
import json,sys,re
import local,parity_check
from window_control import B,K

HERE=Path(__file__).resolve()
HTML=HERE.with_name("two-trees.html")
OUT=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes/two-trees.json"


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def collect():
    trail=sha256()
    visits={}
    readers={k:local.Census(k,160) for k in (B,K)}
    def label(k,a,d):
        if (k,a,d) in visits:
            return visits[k,a,d]
        deg,m,L=readers[k].degree(a,d)
        factors=parity_check.factors(a,d,m)
        f=parity_check.normalized(k,factors,m)
        index=max(j for j,x in enumerate(f) if x)+1-sum(s==0 for z,s in factors)
        need(index==L and 0<=L<=3,("index",k,a,d))
        need(deg==L+(k-a)//(1<<d),"samples")
        visits[k,a,d]=L
        trail.update(f"{k} {a} {d} {deg} {L} {m}\n".encode())
        return L
    common=""
    for d in range(10):
        for a in range(1<<d):
            l=label(B,a,d)
            need(l==label(K,a,d),"early branch")
            common+=str(l)
    tail=[]
    changes=[]
    for d in range(9,55):
        row=""
        for k in (B,K):
            u,l,r=label(k,99,d),label(k,99,d+1),label(k,99+(1<<d),d+1)
            need(1+u-l-r==(2 if k==K and d==54 else 0),"other loss")
            row+=str(l)+str(r)
        tail.append(row)
        if label(B,99,d)!=label(K,99,d):
            changes.append(d)
    need(changes==list(range(50,55)),"first change")
    return dict(common=common,tail="".join(tail)),len(visits),trail.hexdigest()


def check():
    data,n,trace=collect()
    text=HTML.read_text()
    match=re.search(r"^const reads=(.*)$",text,re.M)
    need(match and data==json.loads(match[1]),"reader data changed")
    return dict(scope="Printed addresses only. The union of two evaluations at every node. No extrapolation of the agreement past depth nine.",
        inputs=[B,K],visits=n,levels=[0,9],extra=[99,9,54],trace=trace,
        files={p.name:sha256(p.read_bytes()).hexdigest() for p in
               [HERE,HTML,Path(local.__file__),Path(parity_check.__file__),HERE.with_name("window_control.py")]})


if __name__=="__main__":
    if sys.argv[1:]==["--data"]:
        print(json.dumps(collect()[0],separators=(',',':')))
    else:
        result=check()
        if sys.argv[1:]==["--record"]:
            with OUT.open('x') as f:f.write(json.dumps(result,indent=2)+"\n")
        else:
            need(sys.argv[1:]==[] and result==json.loads(OUT.read_bytes()),"changed input")
        print("Matched",result["visits"],"indices by two methods.")
