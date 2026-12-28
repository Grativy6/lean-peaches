"""Independent exact-integer controls for Gen 1 #143 and #145. No file writes."""
from math import comb,isqrt,lcm,prod
from pathlib import Path
import json
import re

ROOT=Path(__file__).resolve().parent
LABELS=list(range(17))+[32]
BASIS=1_441_440
ELEVEN=[2,3,4,5,7,8,9,11,13,16,32]
LOW=720_720
MID=144_403_552_893_600
TOP=69_720_375_229_712_477_164_533_808_935_312_303_556_800
if not __debug__:
    raise RuntimeError("Keep assertions on")


def count(n):
    return sum(comb(n,j) for j in range(17))


def valid(q):
    return q>16 and all(q%d for d in range(2,isqrt(q)+1))


def decode(b,t):
    path=[]
    while isinstance(t,list):
        d,y,n=t
        path.append(d)
        t=y if b%d==0 else n
    return t,path


def parse_guide():
    text=(ROOT/"common/OneTakesSix.terms").read_text()
    words=iter(text.split("@@ guide\n")[1].split("@@ axes")[0].replace("("," ").replace(")"," ").split())
    def node():
        kind=next(words)
        key=int(next(words))
        if kind=="done":
            return key
        assert kind=="ask"
        return [key,node(),node()]
    T=node()
    assert next(words,None) is None
    return T


def plan():
    text=(ROOT/"rocq/pinned/LabelProgram.v").read_text()
    result=[]
    for f,rows in re.findall(r"^  \((\d+),\[(.*?)\]\)",text,re.M):
        result.append((int(f),[(int(q),int(d)) for q,d in re.findall(r"\((\d+),(\d+)\)",rows)]))
    assert len(result)==31
    return result


def lean_proposals():
    text="\n".join(p.read_text() for glob in ("Meters*.lean","Hop*.lean")
                   for p in sorted((ROOT/"lean/pinned").glob(glob)))
    images={int(q):int(v,16) for q,v in re.findall(r"def (?:support|ink)(\d+) : ℕ := (0x[\da-fA-F]+)",text)}
    periods={int(p):int(d) for p,d in re.findall(r"(?:Meter|Panel) := ⟨(\d+),(\d+),",text)}
    masks={int(q):int(m,16) for q,m in re.findall(r"Meter := ⟨(\d+),\d+,(0x[\da-fA-F]+)⟩",text)}
    assert len(images)==len(periods)==271 and len(masks)==100
    return images,periods,masks


def verify_tables():
    # Independent of Pascal updates in Rocq, and of the packed arithmetic in Lean.
    images,periods,masks=lean_proposals()
    pairs=[(q,d) for _,G in plan() for q,d in G]
    assert len(pairs)==271 and dict(pairs)==periods
    vals=[count(n) for n in range(max(periods))]
    allowed={}
    for q,d in pairs:
        assert valid(q) and d>0 and pow(2,d,q)==1
        image={x%q for x in vals[:q]}
        assert sum(1<<i for i in image)==images[q],q
        good={j for j in range(d) if pow(2,j,q) in image}
        if q in masks:
            assert sum(1<<i for i in good)==masks[q],q
        allowed[q]=good
    print("Prime tables",len(pairs),"rows",sum(periods),"power positions",sum(periods.values()))
    return allowed


def lift(allowed):
    m=1
    S=[0]
    stages=[]
    for j,(f,G) in enumerate(plan(),1):
        start=len(S)*f
        S=[t+m*i for t in S for i in range(f)]
        m*=f
        for q,d in G:
            assert m%d==0
            S=[t for t in S if t%d in allowed[q]]
        assert len(S)==len(set(S)) and set(LABELS)<=set(S)
        if j>=6:
            assert S==LABELS
        stages.append([str(m),f,len(G),start,len(S),sum(q for q,d in G)])
    assert [int(stages[i][0]) for i in (5,13,30)]==[LOW,MID,TOP]
    assert all(lcm(*range(1,k+1)) in {int(y[0]) for y in stages[13:]} for k in range(32,101))
    assert all(lcm(*range(1,k+1))%32 for k in range(16,32))
    assert sum(s[5] for s in stages[14:])==641043
    print("Labels",S,"endpoints",LOW,MID,TOP)
    return stages


def min_work(allowed,stages):
    # Count proposals before filtering. Periods increase strictly by
    # divisibility. At each step apply every available original base table.
    base=[(q,d) for f,gs in plan()[:6] for q,d in gs]
    ds=[m for m in range(1,LOW+1) if LOW%m==0]
    assert len(base)==33 and len(ds)==240
    sizes={}
    costs={1:0}
    paths={1:1}
    for m in ds:
        use=[(d,allowed[q]) for q,d in base if m%d==0]
        sizes[m]=sum(all(t%d in T for d,T in use) for t in range(m))
        if m==1:
            continue
        arcs=[(v+sizes[a]*(m//a),a) for a,v in costs.items() if m%a==0]
        costs[m]=min(v for v,a in arcs)
        paths[m]=sum(paths[a] for v,a in arcs if v==costs[m])
    assert costs[LOW]==sum(row[3] for row in stages[:6])==1987
    for m,_,_,_,n,_ in stages[:6]:
        assert sizes[int(m)]==n
    print("Base orders over 240 divisors, 33 fixed tables. Minimum generated residues",costs[LOW],"optimal chains",paths[LOW])


def questions(T):
    assert lcm(*ELEVEN)==BASIS
    assert [r for r in LABELS if count(r if r!=32 else 33)==2**r]==LABELS
    for M in [BASIS,MID,TOP]:
        for t in [0,1,7,43,10**62+29]:
            keys=set()
            for r in LABELS:
                b=M*t+r
                k=tuple(b%d==0 for d in ELEVEN)
                assert k not in keys
                keys.add(k)
                label,path=decode(b,T)
                assert label==r and len(path)<=6 and set(path)<=set(ELEVEN)
    assert set(decode(1,T)[1])=={2,3,5,7,11,13}
    for d in ELEVEN:
        x={4:2,8:4,16:8,32:16,9:3}.get(d,1)
        assert [t for t in range(1,33) if (x%t==0)!=(d%t==0)]==[d]
    assert decode(17,T)[0]==1
    y=LOW+32
    assert y%LOW==32 and decode(y,T)[0]==16
    assert next(i for i in range(1,108) if (16%i==0)!=(y%i==0))==107
    # Concrete growing family. The proof works at every finite bound.
    for h in range(301):
        odd=prod(i for i in range(1,h+1,2))
        z=16*(2+45045*odd)
        assert z%LOW==32 and all((z%d==0)==(16%d==0) for d in range(1,h+1))
    print("Six and eleven, 270 passing records checked. 301 finite ties. First separation of 16 and 720752 at 107.")


def data(layers,T):
    return 'const layers='+json.dumps(layers,separators=(',',':'))+';\nconst guide='+json.dumps(T,separators=(',',':'))+';\n'


if __name__=='__main__':
    allowed=verify_tables()
    stages=lift(allowed)
    min_work(allowed,stages)
    tree=parse_guide()
    questions(tree)
    assert (ROOT/"layers.js").read_bytes()==data(stages,tree).encode()
    print("PASS #143 + #145. The finite work count does not measure arithmetic or proof replay time.")
