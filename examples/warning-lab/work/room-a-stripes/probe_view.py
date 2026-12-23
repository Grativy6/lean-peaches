"""One whole 46-bit class. Reconstruct to depth 47 by the one-sided
query rule from ReadView.lean. Verify each proposed value with integer
polynomial products and the binomial congruence test, including the cut
width. The finite enumeration itself is external to the Lean proofs.
"""
from pathlib import Path
from hashlib import sha256
import json,sys
import local,parity_check
from window_control import B,K

HERE=Path(__file__).resolve()
OUT=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes/view47-checked.json"
D=47
H=11
E=46


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def tri(d):
    return d*(d+1)//2


def measure(k,d,a,reader):
    degree,c,index=reader.degree(a,d)
    need(0<=a<2**d and c<=k and degree>=0,("bad proposal",k,a,d))
    # Each z_j + 2^s_j X equals the original factor divided by
    # 2^cost_j. The reduced integer product is 2^(d-T) P_c on this disk.
    fac=parity_check.factors(a,d,c)
    vector=parity_check.normalized(k,fac,c)
    m=max(i for i,x in enumerate(vector) if x)
    T=sum(d-s for z,s in fac)
    v=T+c-d
    need(v>=0 and v+d==T+c,("content",a,d))
    need(all(x in (0,2**c) for x in vector),("layer",k,a,d))
    samples=sum(s==0 for z,s in fac)
    need(index+samples==m+1,("index",k,a,d))
    need(degree==index+(k-a)//(1<<d),("full degree",k,a,d))
    # This is precisely the input precision condition in preserves.
    q=max(0,v+1-T)
    width=max([0]+[d-s+q-j+(j.bit_length()-1)
                     for j,(z,s) in enumerate(fac) if j])
    return [index,c,v,m,samples,width]


def audit():
    need(K%(1<<E)==B and (K-B)%(1<<(E+1))!=0,"input class")
    need(H>=4 and tri(D)<2**H,"range")
    reps=[B,B+(1<<E),B+(1<<(E-1)),K]
    readers={k:local.Census(k,160) for k in reps}
    trail=sha256()
    used=0
    def read(k,d,a):
        nonlocal used
        row=measure(k,d,a,readers[k])
        trail.update((json.dumps([k,d,a,*row],separators=(',',':'))+'\n').encode())
        used+=1
        return row
    now=[0]
    levels=[]
    cases=[]
    threshold=tri(H)+D-H
    high=[]
    old={}
    drops=[]
    for d in range(D+1):
        if d<=H:
            need(now==list(range(1<<d)),"early cover")
        need(len(set(now))==len(now) and all(0<=x<1<<d for x in now),"list")
        answers={}
        for a in now:
            row=read(B,d,a)
            if row[-1]>E:
                # Check both classes modulo 2^(E+1). Their union is
                # exactly the initial class, including the representative.
                other=read(B+(1<<E),d,a)
                need(row[0]==other[0] and max(row[-1],other[-1])<=E+1,
                     ("unresolved class",a,d,row,other))
                cases.append([d,a,row,other])
            answers[a]=row[0]
        if d:
            for a in old:
                drop=1+old[a]-answers[a]-answers[a+(1<<(d-1))]
                need(drop==0 or drop>=2,"split")
                if drop:
                    drops.append([d-1,a,drop])
        if d==H:
            high=[a for a in now if answers[a]>=2]
            keep=set(range(threshold+1)).union(high)
            need(max(keep)<1<<H,"gate")
        old={a:x for a,x in answers.items() if d<H or a in keep or x>=2}
        if d>=H:
            need(all(x==1 for a,x in answers.items() if a not in old),"default")
            need(len(old)<=2*(D-H+2*tri(H))+1,"width")
        levels.append([d,len(now),len(old)])
        now=[*old,*(a+(1<<d) for a in old)]
    n=sum(x[1] for x in levels)
    limit=2**(H+1)-1+(D-H)*(4*(D-H+2*tri(H))+2)
    need(n<=limit and len(cases)==1 and cases[0][:2]==[47,2*B+1],"cover")
    need(drops==[[8,138,2]],"shared loss")
    main=used
    a=2*B+1
    # A one-bit shorter input test already fails at this same parent.
    control=read(B+(1<<(E-1)),47,a)
    need(control[0]==1 and cases[0][2][0]==2 and control[-1]<=46,"45 bits")
    # Compare the actual pair on both sides of the fork. The infinite
    # statement for this fork also has a separate Lean proof.
    fork=[]
    for k in [B,K]:
        parent=read(k,47,a)
        left=read(k,48,a)
        right=read(k,48,a+(1<<47))
        need((parent[0],left[0],right[0])==((2,2,1) if k==B else (2,1,2)),"fork")
        fork.append([k,(2*k+1)%(1<<48),parent,left,right])
    return dict(scope="External finite verification of the hypotheses of reconstruct for all k congruent to B mod 2^46. Separate comparison at 48.",
                input=B,bits=E,through=D,gate=H,threshold=threshold,high=high,
                queried=n,evaluations=main,limit=limit,full=2**(D+1)-1,
                columns=["depth","asked","active"],levels=levels,
                measurement=["index","cut","valuation","degree","samples","width"],
                refinements=cases,losses=drops,
                shorter=[B+(1<<(E-1)),47,a,control],fork=fork,
                with_controls=used,trace=trail.hexdigest(),
                files={p.name:sha256(p.read_bytes()).hexdigest() for p in
                       [HERE,Path(local.__file__),Path(parity_check.__file__),
                        *[HERE.with_name(name) for name in ("window_control.py","ViewWidth.lean","ReadView.lean",
                                                          "ViewCost.lean","CentralFork.lean","StripeCongruence.lean")]]})


if __name__=="__main__":
    result=audit()
    initial=json.loads(OUT.with_name("view47.json").read_bytes())
    need(initial["files"]["probe_view.py"]==sha256(OUT.with_name("probe_view_initial.py").read_bytes()).hexdigest(),"first version")
    initial["files"]["probe_view.py"]=result["files"]["probe_view.py"]
    need(result==initial,"change beyond serialization")
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as f:f.write(json.dumps(result,indent=2)+"\n")
    else:
        need(sys.argv[1:]==[] and result==json.loads(OUT.read_bytes()),"saved result mismatch")
    print(result["queried"],"of",result["full"],"readings.",result["evaluations"],"class checks.")
    print("Only refinement",result["refinements"])
    print("Reduced-input control",result["shorter"])
    print("Losses",result["losses"])
