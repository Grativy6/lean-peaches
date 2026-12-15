"""Independent checks of the peak prices and the two CLEAN PEACHES readings."""
import argparse
import os
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import cos, sin, pi, exp, isclose, ceil, floor
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
FIELD="41d7381b79d56c9c880af54ebba443bb5f3d304652dd59c1ac1be0a1ebd286f3"
READER=os.environ.get("CLEAN_PEACHES_READER_SHA256","59c22ff5ff3af4c4c4e9dd7def5ee4afb77f9e7f5840b2d73f81317d2347ad62")


def require(test,why):
    if not test:
        raise ValueError(why)


def unique(pairs):
    out={}
    for k,v in pairs:
        require(k not in out,"repeated field")
        out[k]=v
    return out


def dist(x,y):
    a=abs(x-y)%1
    return min(a,1-a)


def near(u,v):
    require(isclose(u,v,abs_tol=2e-12,rel_tol=2e-12),(u,v))


def traces(chapter):
    path=chapter/"check.py"
    require(sha256(path.read_bytes()).hexdigest()==FIELD,"board check.py")
    field=runpy.run_path(str(path))["field"]
    U=exp(-.5)/32
    def ref(r):
        return r/2*exp((4-r*r)/8)
    def cards(r,x):
        g=.75+min(.25,4*dist(x,0))
        F=ref(r)
        return [F,F*g,max(F*g,min(g+r-2,4-g-r))]
    # Start from Cartesian velocity, project it along each sampled tangent.
    count=0
    for j in range(6):
        x=(2*j+1)/12
        s,c=sin(2*pi*x),cos(2*pi*x)
        for i in range(257):
            r=i/32
            u,v,_=field(1,8,r*c,r*s)
            for z in cards(r,x):
                near(z,(v*c-u*s)/U)
            count+=1
    # The angle step 1/256 moves the bent maximum by 1/64 at most.
    # A radial grid of step 1/64 therefore resolves each designed maximum.
    records=[set() for _ in range(3)]
    prev=None
    for j in range(257):
        row=[cards(i/64,j/256) for i in range(385)]
        if prev:
            require(max(abs(u-v) for A,B in zip(row,prev) for u,v in zip(A,B))<=4/256+1e-12,"slope")
        prev=row
        near(row[128][1],row[128][2])
        for k,col in enumerate(zip(*row)):
            peak=col.index(max(col))
            require(all((a<b if i<peak else a>b) for i,(a,b) in enumerate(zip(col,col[1:]))),"turning")
            d=min(j,256-j)
            h=max(0,16-d)
            near(peak,128+h*(k==2))
            near(max(col),1-h/64*(k==1))
            require(1e-12>max(a-b-.25 for a,b,_ in row),"reference vs dim")
            records[k].add((peak,round(max(col)*64)))
    answers={}
    for name,data in zip(("reference","dim","bent"),records):
        radii=len({x for x,y in data})
        heights=len({y for x,y in data})
        yes=lambda b: "yes" if b else "no"
        answers[name]={"one-radius":yes(radii==1),"one-height":yes(heights==1),
                       "circle":yes(radii==heights==1),"profile":name}
    return answers,{"field_sha256":FIELD,"speed":U,"rays_x_radii":count,"grid":[257,385],
                    "north_r2":cards(2,0),"north_peaks":[[2,1],[2,.75],[2.25,1]]}


def thresholds():
    # Squared errors avoid all square roots in comparisons with 1/8.
    for j in range(1,131):
        require((Q(1,j)<Q(1,8)**2)==(j>64),"roster fee")
    require(1-Q(1,8)==Q(3,4)+Q(1,8)==Q(7,8),"shared report")
    def fee(n,a):
        return 4*n**3/(n*a-2)**2
    prices={}
    for i in range(1,100):
        a=Q(i,100)
        pairs=[(fee(n,a),n) for n in range(1,801) if n*a>2]
        best,n=min(pairs)
        require((best,n)==min((fee(m,a),m) for m in {floor(6/a),ceil(6/a)}),"count")
        require((best*a**3==54)==(n*a==6) and best*a**3>=54,"cubic")
        if i in (5,10):
            e=(a-Q(2,n))/2
            require(e>0 and n/e**2==best,"allocation")
            require(best=={5:432000,10:54000}[i],"price")
            for j in range(n):
                d=dist(Q(2*j+1,2*n),0)
                g=1-a+min(a,4*d)
                require(abs(1-e-g)<=e and g<=1,"boundary record")
            require((best+1)*(a-Q(2,n))**2>4*n,"one more unit")
            prices[str(a)]={"infimum":int(best),"N":n,"error_at_tie":str(e),
                            "common_report":str(1-e)}
    return {"roster_threshold":64,"tie":"7/8","margin_grid_count":99,"by_margin":prices}


def hidden():
    # Include the first sensor only one billionth beyond the measured ring.
    # For a loose cap the same exact readings still allow a faster ridge.
    radii=[Q(0),Q(4,3),Q(2),2+Q(1,10**9),Q(21,10),Q(5)]
    c=max([1]+[3/(r-2) for r in radii if r>2])
    tau=Q(1,10)
    cases=[]
    for mu in (Q(0),Q(1,20),tau):
        a=tau-mu
        notes=[]
        for j in range(401):
            d=dist(Q(j,400),0)
            g=1-a+min(a,4*d)
            k=1-a+min(2*tau-a,4*d)
            peak=2+(k-g)/(2*c)
            top=(k+g)/2
            require(g+c*(peak-2)==k-c*(peak-2)==top<=1+mu,"peak")
            notes.append((peak,top))
            for r in radii:
                tent=min(g+c*(r-2),k-c*(r-2))
                require(tent<=g*max(0,1-abs(r-2)),"no tent at probes")
                if mu==tau:
                    require(g==1,"exact trace")
        require(max(y for x,y in notes)-min(y for x,y in notes)==tau,"failure at equality")
        cases.append({"allowance":str(mu),"fastest":str(max(h for r,h in notes)),
                      "peak_shift":str(max(r for r,h in notes)-2),"slowest_peak":str(min(h for r,h in notes))})
    return {"c":int(c),"radii":[str(r) for r in radii],"cases":cases}


def exchange(reader,temp,answers):
    exe=temp/"reader"
    shutil.copy2(reader,exe)
    require(sha256(exe.read_bytes()).hexdigest()==READER,"reader pin")
    def run(*args):
        return json.loads(subprocess.check_output([exe,*args],timeout=8),object_pairs_hook=unique)
    def wire(name,value):
        target=temp/name
        target.write_text(json.dumps(value),encoding="utf-8")
        return target
    base=HERE/"board.json"
    data=json.loads(base.read_bytes(),object_pairs_hook=unique)
    states=data["states"]
    require(len(states)==3 and {r["id"]:r["answers"] for r in states}==answers,"card answers")
    require({row["reading"] for row in states}=={"F on rays 1,3,5,7,9,11 of 12"},"base reading")
    for q,s in data["subjects"].items():
        require(s["source"] in ("Rays.lean","Three.lean") and
                sha256((HERE/s["source"]).read_bytes()).hexdigest()==s["source_sha256"],"Lean pin")
    def read_all(path):
        labels={}
        messages={}
        for q in data["questions"]:
            book=run("--receipt",path,q)
            labels[q]=[book["labels_needed"],book["fixed_width_bits"]]
            for row in states:
                name=row["id"]
                msg=run("--send-receipt",path,q,name)
                result=run("--read-receipt",path,wire("packet",msg))
                require(result["answer"]==row["answers"][q] and result["packet"]==msg and
                        result["decoder_subject"]==data["subjects"][q]==msg["subject"],"round trip")
                messages[q,name]=msg
        return labels,messages
    before,msgs=read_all(base)
    require(before=={"one-radius":[2,1],"one-height":[2,1],"circle":[2,1],"profile":[3,2]},"before")
    statuses=Counter()
    for q in ("circle","one-radius","one-height"):
        mapping={row["id"]:row["answers"][q] for row in states}
        rule={"profile":"clean-peaches.vocabulary/1","destination_question":q,
              "source_codebook":msgs["profile","reference"]["codebook_sha256"],
              "destination_codebook":msgs[q,"reference"]["codebook_sha256"],
              "answers_at":{states[0]["reading"]:mapping}}
        for row in states:
            name=row["id"]
            msg=msgs["profile",name]
            out=run("--translate-receipt",base,base,wire("packet",msg),wire("rule",rule))
            trace=out.pop("translation")
            result="unique" if list(mapping.values()).count(mapping[name])==1 else "ambiguous"
            require(trace["source_packet"]==msg and out==msgs[q,name] and
                    trace["return_at_this_reading"]==result,"translation")
            statuses[result]+=1
    # Simulate the proved comparison at energy 65. This is a binary
    # observation made from a report, not a zero-error peak estimate.
    for s in data["subjects"].values():
        s["domain"]+=" Also compare the report at radius 2 and zero turns with 7/8 at energy 65."
    for row in states:
        row["reading"]+=" | above 7/8" if row["id"]=="reference" else " | below 7/8"
    after,more=read_all(wire("extended.json",data))
    require(after=={"one-radius":[2,1],"one-height":[2,1],"circle":[1,0],"profile":[2,1]},"after")
    return {"reader_sha256":READER,"labels_and_bits_before":before,"labels_and_bits_after":after,
            "round_trips":len(msgs)+len(more),"profile_translation_returns":dict(statuses)}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reader",required=True,type=Path)
    parser.add_argument("--chapter",required=True,type=Path)
    args=parser.parse_args()
    answers,receipt=traces(args.chapter)
    with TemporaryDirectory(prefix="test-") as folder:
        data={"traces":receipt,"prices":thresholds(),"hidden":hidden(),
              "exchange":exchange(args.reader,Path(folder),answers)}
    print(json.dumps(data,indent=2))
