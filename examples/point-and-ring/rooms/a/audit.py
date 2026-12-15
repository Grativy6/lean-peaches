"""Independent interval, angular, radial and codebook controls for Room A."""
import argparse
import os
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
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


def cost(n,l):
    if 2*n<=l:
        return None
    return 4*n/(1-l/(2*n))**2


def optimum():
    for k in range(97):
        l=Q(k,8)
        fees=[(cost(n,l),n) for n in range(1,129) if 2*n>l]
        chosen=[max(1,floor(3*l/2)),max(1,ceil(3*l/2))]
        select=min((cost(n,l),n) for n in chosen if 2*n>l)
        require(select==min(fees),("integer candidates",l))
    at4=[cost(n,Q(4)) for n in range(3,10)]
    require(at4[3]==54 and at4[2]==Q(500,9) and at4[4]==Q(1372,25),"six")
    return list(map(str,at4))


def allocations(n):
    # Exact comparison of the two possible report intervals, including
    # their endpoints. On these grids every arc endpoint lies on a tick
    # of the 48-part circle. 96 ticks also test every intervening segment.
    tol=[None,Q(1,6),Q(1,4),Q(1,3),Q(1,2)]
    grid=[Q(2*i+1,2*n) for i in range(n)]
    options=[]
    for x in grid:
        row=[(0,0,0)]
        for e in tol[1:]:
            mask=0
            for t in range(96):
                v=min(1,4*dist(x,Q(t,96)))
                if v+e<1-e:
                    mask |= 1<<t
            radius=(1-2*e)/4
            require(all(((x+b*radius)*48).denominator==1 for b in [-1,1]),"tick")
            row.append((mask,int(e**-2),int(1>2*e)))
        options.append(row)
    cases=wins=0
    best=None
    bound={j:cost(j,Q(4)) for j in range(3,n+1)}
    for row in product(*options):
        cases+=1
        seen=total=used=0
        for arc,j,k in row:
            seen|=arc
            total+=j
            used+=k
        if seen+1==1<<96:
            require(used>=3 and total>bound[used] and total>54,"lower bound")
            wins+=1
            if best is None or total<best:
                best=total
    require(cases==5**n and 0<wins<cases,"allocation census")
    return {"schedules":cases,"guarantees":wins,"least_on_discrete_menu":best}


def controls(chapter):
    source=chapter/"check.py"
    require(sha256(source.read_bytes()).hexdigest()==FIELD,"Cartesian source pin")
    field=runpy.run_path(str(source))["field"]
    def signed(c,s,r,t):
        ux,uy,_=field(c,s,r*cos(t),r*sin(t))
        return uy*cos(t)-ux*sin(t)
    def near(x,y):
        require(isclose(x,y,rel_tol=1e-12,abs_tol=1e-14),("numeric",x,y))
    U=exp(-.5)/32
    for i in range(72):
        t=i*pi/36
        near(signed(1,8,2,t),U)
        near(signed(4*exp(-.25),16,2,t),U)
        require(U-max(signed(1,8,1,t),signed(1,8,3,t))>U/6,"guard separation")
    peak=[]
    for c,s in ((1,8),(4*exp(-.25),16)):
        peak.append(max(range(5001),key=lambda j:signed(c,s,j/1000,.73))/1000)
    require(peak==[2,2.828],"sampled radii")
    centre=[Q(2*i+1,72) for i in range(36)]
    edges=[Q(i,36) for i in range(36)]
    aligned=[]
    for j in range(720):
        d=min(dist(x,Q(j,720)) for x in centre)
        f=min(dist(x,Q(j,720)) for x in edges)
        require(d+f==Q(1,72),"stagger")
        aligned.append(2*d)
    require(max(aligned)==Q(1,36),"aligned")
    near(54/U**2,55296*exp(1))
    return {"cartesian_sha256":FIELD,"peak_radius_grid":peak,"speed":U,
            "h1_one":4/U**2,"h1_six":54/U**2,"h1_bracket_sufficient":139968/U**2,
            "staggered_max":"1/72","aligned_max":"1/36"}


def packets(reader,temp):
    exe=temp/"reader"
    shutil.copy2(reader,exe)
    require(sha256(exe.read_bytes()).hexdigest()==READER,"reader pin")
    path=HERE/"board.json"
    raw=path.read_bytes()
    board=json.loads(raw,object_pairs_hook=unique)
    subjects=board["subjects"]
    for subject in subjects.values():
        require(subject["source_sha256"]==sha256((HERE/"Demo.lean").read_bytes()).hexdigest(),
                "source declaration")
    angles=[Q(2*i+1,12) for i in range(6)]
    ids={"constant",*(f"notch-{j}" for j in range(6))}
    states=board["states"]
    require(len(states)==7 and {row["id"] for row in states}==ids,"roster")
    for row in states:
        k=row["id"]
        j=int(k[-1]) if k!="constant" else None
        speeds=[1 if j is None else min(1,4*dist(x,Q(j,6))) for x in angles]
        low=list(map(Q,row["reading"].split()))
        require(low==[Q(2,3)]*6 and all(abs(y-v)<=Q(1,3) for y,v in zip(low,speeds)),"record")
        answers={"probe-signs":"yes" if min(speeds)>0 else "no",
                 "everywhere":"yes" if j is None else "no",
                 "stop-position":"none" if j is None else f"{j}/6"}
        require(row["answers"]==answers,"answers")
    def run(*args):
        return json.loads(subprocess.check_output([exe,*args],timeout=8),object_pairs_hook=unique)
    def wire(name,value):
        target=temp/name
        target.write_text(json.dumps(value),encoding="utf-8")
        return target
    messages={}
    labels={}
    for question in board["questions"]:
        choices=run("--receipt",path,question)
        labels[question]=[choices["labels_needed"],choices["fixed_width_bits"]]
        for row in states:
            msg=run("--send-receipt",path,question,row["id"])
            read=run("--read-receipt",path,wire("packet",msg))
            require(read["answer"]==row["answers"][question] and read["packet"]==msg and
                    read["decoder_subject"]==subjects[question]==msg["subject"],"round trip")
            messages[question,row["id"]]=msg
    require(labels=={"probe-signs":[1,0],"everywhere":[2,1],"stop-position":[7,3]},"labels")
    histories=Counter()
    for src,dst in (("stop-position","everywhere"),("everywhere","probe-signs")):
        relation={r["answers"][src]:r["answers"][dst] for r in states}
        rule={"profile":"clean-peaches.vocabulary/1","destination_question":dst,
              "source_codebook":messages[src,"constant"]["codebook_sha256"],
              "destination_codebook":messages[dst,"constant"]["codebook_sha256"],
              "answers_at":{states[0]["reading"]:relation}}
        for r in states:
            msg=messages[src,r["id"]]
            mapped=run("--translate-receipt",path,path,wire("packet",msg),wire("map",rule))
            trace=mapped.pop("translation")
            possibilities={x["answers"][src] for x in states if x["answers"][dst]==r["answers"][dst]}
            expected="unique" if len(possibilities)==1 else "ambiguous"
            require(trace["source_packet"]==msg and mapped==messages[dst,r["id"]]
                    and trace["return_at_this_reading"]==expected,"provenance or inversion")
            histories[expected]+=1
    return {"reader_sha256":READER,"labels_and_bits":labels,"round_trips":len(messages),
            "translations":dict(histories)}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reader",required=True,type=Path)
    parser.add_argument("--chapter",required=True,type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(prefix="exchange-") as folder:
        data={"fees_for_N_3_to_9":optimum(),"schedules":{n:allocations(n) for n in (6,8)},
              "radial":controls(args.chapter),"receipt":packets(args.reader,Path(folder))}
    print(json.dumps(data,indent=2))


if __name__=="__main__":
    main()
