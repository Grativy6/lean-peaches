"""Exercise the degree-based pruning rule on existing completed cases.
The moment reader supplies degrees in this timing control. The Lean pruning
and density proofs use normalized polynomials directly, with no table input.
"""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import sys,json
from local import Census

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
K = 1082027908414798


def require(ok,why):
    if not ok:
        raise ArithmeticError(why)


def triangle(d):
    return d*(d+1)//2


def run(k,bits):
    d=k.bit_length()
    h=max(4,triangle(d).bit_length())
    allowance=max(d-h,0)+2*triangle(h)
    limit=2*allowance+1
    seen=Counter()
    opened=Counter()
    closed=Counter()
    reader=Census(k,bits)
    drops=[]
    def degree(a,i):
        seen[i]+=1
        return reader.degree(a,i)[0]
    def visit(a,i,D,watch):
        require(D>=0,"negative degree")
        if D<=1:
            closed['terminal']+=1
            return
        rank=max(k-a,0)>>i
        spare=D-rank
        require(0<=spare<=i,"surplus")
        if i==h:
            watch=(a<=triangle(h)+max(d-h,0) or (a<=k and spare>=2))
        if i>=h and spare<=1 and not watch:
            closed['skipped']+=1
            return
        require(i<2*bits,"unresolved")
        opened[i]+=1
        require(i<h or opened[i]<=limit,"width")
        r=a+(1<<i)
        lft,rgt=degree(a,i+1),degree(r,i+1)
        loss=D-lft-rgt
        require(loss==0 or loss>=2,"impossible split")
        if loss:
            drops.append([a,i,loss])
        visit(a,i+1,lft,watch)
        visit(r,i+1,rgt,False)
    visit(0,0,degree(0,0),False)
    require(sum(seen.values())==2*sum(opened.values())+1,"incomplete tree")
    return dict(k=k,bits=d,early=h,ceiling=limit,
                width=max([0]+[t for i,t in opened.items() if i>=h]),
                visited=sum(seen.values()),expanded=sum(opened.values()),
                skipped=closed['skipped'],deepest=max(seen),
                certifiedDeficitBound=min(2*triangle(d),2*allowance),
                distinct=k-sum(v[2] for v in drops),losses=sorted(drops))


def main():
    saved=OUT/'pruning.json'
    files=[HERE/'local.py',Path(__file__),OUT/'counts.txt',OUT/'losses.txt',OUT/'ExactAudit.json']
    original=[list(map(int,x.split())) for x in files[2].read_text().splitlines()]
    require([k for k,*_ in original]==list(range(2,2049)),"scope")
    losses={}
    for line in files[3].read_text().splitlines():
        k,a,d,m,*_=map(int,line.split())
        losses.setdefault(k,[]).append([a,d,m])
    audit=json.loads(files[4].read_bytes())
    require("Stripes.four_exact" in audit["axioms"],"missing proof target")
    total=0
    maximum=0
    cuts=0
    trail=sha256()
    examples=[]
    for k,c,used,*_ in original:
        z=run(k,72)
        require(z["distinct"]==c and z["losses"]==sorted(losses.get(k,[])),("wrong result",k,z))
        require(z["visited"]<=used and k-c<=z["certifiedDeficitBound"],("bound",k))
        trail.update((json.dumps(z,separators=(',',':'))+'\n').encode())
        total+=z["visited"]
        cuts+=z["skipped"]
        maximum=max(maximum,z['width'])
        if k in (14,27,29,59,78,511,1023,2048):
            examples.append(z)
    large=run(K,160)
    require(large["distinct"]==K-4 and large["losses"]==[[99,54,2],[138,8,2]],"large mismatch")
    raw=sum(row[2] for row in original)
    report=dict(range=[2,2048],inputs={p.name:sha256(p.read_bytes()).hexdigest() for p in files},
                previous=raw,visited=total,skipped=cuts,maxLateWidth=maximum,
                digest=trail.hexdigest(),examples=examples,large=large)
    if sys.argv[1:]==["--record"]:
        with saved.open("x") as out:out.write(json.dumps(report,indent=2)+"\n")
    else:
        require(sys.argv[1:]==[] and report==json.loads(saved.read_bytes()),"record changed")
    print("PASS",len(original),"counts and loss lists.",raw,"to",total,"degree calls, max late width",maximum)
    print(large)


if __name__=="__main__":
    main()
