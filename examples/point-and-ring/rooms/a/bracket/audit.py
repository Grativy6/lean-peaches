"""Checks on the price interval, open/closed boundaries and finite exchange."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import factorial, sin,cos,pi,isclose
from pathlib import Path
import json
import os
import re
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory
import triad as calc

HERE=Path(__file__).resolve().parent
PIN=os.environ.get("CLEAN_PEACHES_READER_SHA256","59c22ff5ff3af4c4c4e9dd7def5ee4afb77f9e7f5840b2d73f81317d2347ad62")
FIELD="41d7381b79d56c9c880af54ebba443bb5f3d304652dd59c1ac1be0a1ebd286f3"


def check(ok,msg):
    if not ok:
        raise ValueError(msg)


def bracket(x):
    # Taylor to degree 32 with the entire positive tail bounded by a geometric series.
    lo=sum(x**i/factorial(i) for i in range(33))
    return lo,lo+x**33/factorial(33)/(1-x/34)


def deficits(chapter):
    f,g=bracket(Q(5,8))
    u,v=bracket(Q(3,8))
    d=(1-Q(3,2)/f,1-Q(3,2)/g)
    D=(1-v/2,1-u/2)
    for name,val in (("outer",d),("inner",D)):
        lo,hi=calc.GAPS[name]
        check(lo<val[0]<val[1]<hi,"gap")
    script=chapter/"check.py"
    check(sha256(script.read_bytes()).hexdigest()==FIELD,"chapter pin")
    vector=runpy.run_path(str(script))["field"]
    for j in range(58):
        t=2*pi*j/58
        def probe(r):
            a,b,_=vector(1,8,r*cos(t),r*sin(t))
            return -a*sin(t)+b*cos(t)
        for r,val in ((1,D),(3,d)):
            check(isclose(1-probe(r)/probe(2),float(val[0]),abs_tol=1e-14,rel_tol=1e-12),"vector")
    return d,D


def decimals(pair,places):
    div=10**places
    low,high=pair
    check(0<=low<=high,"outward rounding")
    def show(n):
        return str(n//div)+"."+str(n%div).zfill(places)
    return [show((div*low)//1),show(-((-div*high)//1))]


def optimum(d,D):
    a,b=(tuple(t-Q(2,29) for t in x) for x in (d,D))
    def derivative(x,a,b):
        return 1/(a-x)**3+1/(b-x)**3-1/x**3
    def isolate(s,t):
        lo,hi=Q(0),s
        for _ in range(72):
            x=(lo+hi)/2
            if derivative(x,s,t)<0:
                lo=x
            else:
                hi=x
        return lo,hi
    lo=isolate(a[0],b[0])[0]
    hi=isolate(a[1],b[1])[1]
    check(0<lo<hi<a[0] and derivative(lo,a[0],b[0])<0<derivative(hi,a[1],b[1]),"root enclosure")
    low=116*(1/hi**2+1/(a[1]-lo)**2+1/(b[1]-lo)**2)
    high=116*(1/lo**2+1/(a[0]-hi)**2+1/(b[0]-hi)**2)
    x,y,z=[calc.SPANS[k] for k in ("middle","outer","inner")]
    example=116*(1/x**2+1/y**2+1/z**2)
    check(x+y<a[0] and x+z<b[0],"proposed profile")
    check(Q("62435.202")<low<high<example<Q("62435.205"),"Lean price window")
    return {"tight_gap":decimals(d,15),"wide_gap":decimals(D,15),"optimal_middle_twice_error":decimals((lo,hi),17),
            "infimum":decimals((low,high),12),"implemented":decimals((example,example),10),
            "old_cost_fraction_saved":decimals((1-example/139968,1-example/139968),10)}


def rates():
    values={}
    for row in (HERE/"Weights.lean").read_text().splitlines():
        if not row.startswith("def r"):
            continue
        tag=row.split()[1]
        l,B,u,C,T=map(Q,re.findall(r"[0-9.]+",row.split(":=")[1]))
        for k,v in ((l,B),(u,C),(l+u,T)):
            check(0<v**3<=27*k**2,"AM-GM plane")
            def left(x):
                return k*x**3<=8 and 4/x**2+k*x-v>=Q("1.6")
            def right(x):
                return k*x**3>=8 and 4/x**2+k*x-v>=Q("1.6")
            check(left(Q(".13")) if k==u else left(Q(".061")) and right(Q(".069")),"walls")
        check(l>10000 and T-B+Q("1.6")<=C,"shared terms")
        X=2*B-l*calc.GAPS["outer"][1]
        Y=C+T-B-u*calc.GAPS["inner"][1]
        m,n=29+int(tag[1]),28+int(tag[2])
        check((X if m==30 else -X)>=2 and (Y if n==29 else -Y)>=2,"directions")
        base=2*(l+u)+m*X+n*Y
        check(base>Q("62433.7") and (m!=n or base>Q("62435.202")),"dual lower bound")
        values[f"{m}/{n}"]=decimals((base,base),6)
    check(len(values)==4,"weight coverage")
    return values


def layouts():
    menu=(None,Q(1,8),Q(1,4))
    arms=[[(Q(j,4),v) for j,v in enumerate(p) if v is not None]
          for p in product(menu,repeat=4) if any(p)]
    # Corners and breakpoints lie at multiples of 1/64 for these rational inputs.
    samples=[]
    for r in arms:
        vals=[]
        for k in range(64):
            vals.append(min(int(a*64)+4*min(abs(k-int(p*64)),64-abs(k-int(p*64))) for p,a in r))
        samples.append(vals)
    counts=Counter()
    for i,x in enumerate(arms):
        for j,y in enumerate(arms):
            exact=Q(max(v+w for v,w in zip(samples[i],samples[j])),64)
            report=calc.compare(x,y,(exact,exact+Q(1,10000)))
            check(Q(report["worst_loss"])==exact,"uneven arrays")
            counts["uneven"]+=1
    for n in range(1,41):
        for shift in range(5):
            tab=calc.layout(n,Q(shift,8))
            # Distances to two rotated lattices add to at most one gap minus the rotation.
            limit=calc.SPANS["middle"]+calc.SPANS["outer"]+4*(1-Q(shift,8))/n
            out=calc.compare(tab["middle"],tab["outer"],calc.GAPS["outer"])
            check(limit==Q(out["worst_loss"]),"offset array")
            counts["regular"]+=1
    check(counts=={"uneven":6400,"regular":200},"census size")
    return dict(counts)


def geometry(d,D):
    mid=Q(".969")
    reports={"middle":mid,"inner":Q(".797"),"outer":Q(".835")}
    # Check the reference and the three clipped traces at both ends of the gap brackets.
    for x,y in product(d,D):
        nominal={"middle":1,"outer":1-x,"inner":1-y}
        for tag in ("neither","outer","inner","both"):
            for ring in nominal:
                base=nominal[ring]
                for k in range(29):
                    diff=abs(Q(k,29)-Q(1,58))
                    offset=4*min(diff,1-diff)
                    value=base
                    if tag!="neither":
                        if ring=="middle":
                            value=min(1,Q(".9")+offset)
                        if ring!="middle" and tag in (ring,"both"):
                            value=max(base,Q(".9")-offset)
                    check(2*abs(value-reports[ring])<=calc.SPANS[ring],"aligned sample")
    for key in ("inner","outer"):
        check(mid-reports[key]>(calc.SPANS["middle"]+calc.SPANS[key])/2+Q(2,29),"staggered record")
    return {"controls":4,"probes":87,"gap_endpoints":4}


def exchange(folder,exe):
    reader=folder/"reader"
    shutil.copy2(exe,reader)
    check(sha256(reader.read_bytes()).hexdigest()==PIN,"reader pin")
    path=HERE/"board.json"
    data=json.loads(path.read_bytes(),object_pairs_hook=calc.unique)
    for s in data["subjects"].values():
        check(s["source_sha256"]==sha256((HERE/"AllPeaks.lean").read_bytes()).hexdigest(),"Lean pin")
    cases=data["states"]
    check(len(cases)==4 and len({x["reading"] for x in cases})==1,"domain")
    def run(*args):
        return json.loads(subprocess.check_output([reader,*args],timeout=10),object_pairs_hook=calc.unique)
    def save(key,msg):
        dest=folder/key
        dest.write_text(json.dumps(msg))
        return dest
    results={}
    packets={}
    for q in data["questions"]:
        out=run("--receipt",path,q)
        results[q]=[out["labels_needed"],out["fixed_width_bits"]]
        for row in cases:
            msg=run("--send-receipt",path,q,row["id"])
            answer=run("--read-receipt",path,save("packet",msg))
            check(answer["answer"]==row["answers"][q] and answer["packet"]==msg and
                  answer["decoder_subject"]==data["subjects"][q],"exchange")
            packets[q,row["id"]]=msg
    check(results=={"some-inside":[1,0],"all-inside":[2,1],"contact":[4,2]},"bits")
    controls={r["answers"]["contact"] for r in cases}
    check(controls=={"neither","inner","outer","both"},"all alternatives")
    for r in cases:
        a=r["answers"]
        check(a["some-inside"]=="yes" and a["all-inside"]==("yes" if a["contact"]=="neither" else "no"),
              "meaning")
    statuses=Counter()
    for src,dst in (("contact","all-inside"),("all-inside","some-inside")):
        first=cases[0]
        mapping={r["answers"][src]:r["answers"][dst] for r in cases}
        terms={"profile":"clean-peaches.vocabulary/1","destination_question":dst,
               "source_codebook":packets[src,first["id"]]["codebook_sha256"],
               "destination_codebook":packets[dst,first["id"]]["codebook_sha256"],
               "answers_at":{first["reading"]:mapping}}
        for r in cases:
            msg=packets[src,r["id"]]
            out=run("--translate-receipt",path,path,save("msg",msg),save("rule",terms))
            record=out.pop("translation")
            expected="unique" if src=="contact" and r["answers"][dst]=="yes" else "ambiguous"
            check(record["source_packet"]==msg and out==packets[dst,r["id"]]
                  and record["return_at_this_reading"]==expected,"translation")
            statuses[expected]+=1
    return {"labels_and_bits":results,"round_trips":len(packets),"returns":dict(statuses),
            "reader_sha256":PIN}


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--reader",type=Path,required=True)
    p.add_argument("--chapter",type=Path,required=True)
    args=p.parse_args()
    d,D=deficits(args.chapter)
    with TemporaryDirectory(prefix="test-") as folder:
        report={"price":optimum(d,D),"planes":rates(),"layouts":layouts(),
                "aligned":geometry(d,D),"packets":exchange(Path(folder),args.reader)}
    print(json.dumps(report,indent=2))
