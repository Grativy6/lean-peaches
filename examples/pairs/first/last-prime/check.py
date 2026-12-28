"""Exact, separate arithmetic for #147 and #149. Python 3.11+, offline."""
import math
import re
import json
from bisect import bisect_left
from pathlib import Path
from math import comb,gcd,lcm,prod

ROOT=Path(__file__).resolve().parent
P=[17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]
T=1<<4200
M=prod(P)
PICK=71270956347639663183344833735945298490015588005028887247722737190794347750096912
Z81=37002008445610036842837247278254416
LABELS={*range(17),32}
if not __debug__:
    raise RuntimeError("Keep assertions on")


def ways(n):
    return sum(comb(n,j) for j in range(17))


def read(path):
    return (ROOT/path).read_text(encoding="utf-8")


def live(q):
    return [x for x in range(q) if (ways(x)-T)%q==0]


def edge():
    lo=1
    hi=1<<270
    while hi-lo>1:
        mid=(lo+hi)//2
        if ways(mid)>T:
            hi=mid
        else:
            lo=mid
    assert ways(lo)<T<ways(hi)
    return hi


def odd_all():
    residues=[0]
    for p in P:
        w=M//p * pow(M//p,-1,p)
        residues=[(s+w*i)%M for i in live(p) for s in residues]
    assert len(set(residues))==len(residues)==4320 and not live(83)
    return residues


def readings(n):
    a=ways(n)
    assert T<a<2*T and (a-T)%M==0 and a%83!=30
    return 4200-(a-T).bit_length(),(a & -a).bit_length()-1


def nearest(s,odds,ends,d):
    # Different grouping from the formal pair. Transform all 4320 odd
    # residues once and search the cyclic successor for each binary choice.
    t=16<<d
    inv=pow(t,-1,M)
    ys=sorted(y*inv%M for y in odds)
    def take(b):
        x=s+(b-s)%t
        y=x*inv%M
        j=bisect_left(ys,y)
        return x+t*((ys[j%len(ys)]-y)%M)
    return min(map(take,ends))


def profile():
    first=edge()
    odds=odd_all()
    ends=list(range(16))
    out=[]
    for d in range(186):
        n=nearest(first,odds,ends,d)
        h,l=readings(n)
        assert l>=d
        out.append((n,h,l))
        ends=[z for x in ends for z in (x,x+(16<<d)) if ways(z)%(2<<d)==0]
        assert len(ends)==16 and len({i%16 for i in ends})==16
    return out


def records(rows):
    # Ensure that the independently regenerated first rows are exactly
    # the records used in both proof assistants, including the CRT weights.
    x=prod([19,23,37,47,53,59,67,79,17,31])
    y=M//x
    proposals=[]
    d=0
    while d<=184:
        n,h,z=rows[d]
        u=min(184,z)
        assert all(row==rows[d] for row in rows[d:u+1])
        K=16<<d
        total=M*K
        w=[(total//q)*pow(total//q,-1,q) for q in (K,x,y)]
        assert (sum(w)-1)%total==0
        proposals.append([d,u,h,n,*w])
        d=u+1
    raw=read("lean/pinned/DigitRecords.lean")
    lean=[list(map(int,item.split(","))) for item in re.findall(r"⟨([0-9,]+)⟩",raw)]
    raw=read("rocq/pinned/DigitRecords.v")
    rocq=[list(map(int,item.split())) for item in re.findall(r"ticket ([0-9 ]+)",raw)]
    assert len(proposals)==92 and proposals==lean==rocq
    return [[d,u,h,str(n)] for d,u,h,n,*_ in proposals]


def intervals(w,rows):
    # An exact cover of the split positions by shortest-row intervals.
    d=0
    answer=[]
    while d<=w:
        reaches=[i for i,(n,h,l) in enumerate(rows[:w+1]) if d<=i and w-d<=h]
        if not reaches:
            return None
        v=max(reaches)
        answer.append((d,v))
        d=v+1
    return answer


def inspect(rows):
    assert all(x<=y and u>=v for (x,u,_),(y,v,_) in zip(rows,rows[1:]))
    assert readings(PICK)==(90,84) and ways(PICK)%83==49 and T%83==30
    assert [i for i in range(167) if 166-i<=90 and i<=84]==list(range(76,85))
    assert min(h+d for d,(n,h,l) in enumerate(rows))==184
    assert [d for d,(n,h,l) in enumerate(rows) if h+d<185]==[21,117]
    pairs=intervals(166,rows)
    assert [i for i,_ in pairs]==[0,20,41,66,91,113,133,154]
    assert [j for _,j in pairs]==[19,40,65,90,112,132,153,166]
    assert max(min(166,h)+d-165 for d,(_,h,l) in enumerate(rows[:167]))==33
    assert rows[104][1]==94
    for w in range(185):
        pairs=intervals(w,rows)
        assert pairs and all(rows[j][1]>=w-i for i,j in pairs)
        assert all(rows[v][1]<w-i for (i,j),(v,t) in zip(pairs,pairs[1:]))
    assert len(intervals(184,rows))==45
    print("92 first rows checked on all 185 depths. Digit budget 184. At 185 only 21,117 fail.")
    print("166 digits: one row covers at most 33, eight suffice and are needed. At 184:",len(pairs))


def recover():
    code=read("rocq/pinned/LabelProgram.v")
    steps=[]
    for f,raw in re.findall(r"^  \((\d+),\[(.*?)\]\)",code,re.M):
        steps.append((int(f),[(int(q),int(d)) for q,d in re.findall(r"\((\d+),(\d+)\)",raw)]))
    w=[tuple(map(int,t)) for t in re.findall(r"⟨(\d+),(\d+),(\d+)⟩",
        read("lean/pinned/TurnTables.lean"))]
    assert len(w)==18
    assert w==[tuple(map(int,t)) for t in re.findall(r"\((\d+),(\d+),(\d+)\)",
        read("rocq/pinned/LastTurns.v"))]
    return steps[:24]+[(71,[(q,d) for q,i,d in w])]+steps[25:28]+[(1,[(11503,5751)])],w


def primes(q):
    return [v for v in range(17,q+1) if all(v%a for a in range(2,math.isqrt(v)+1))]


def vary():
    prefix=primes(11502)
    assert len(prefix)==1381 and primes(82)==P
    stages,w=recover()
    vals=[ways(i) for i in range(11503)]
    hits={0}
    m=1
    path=[]
    for f,tests in stages:
        hits={r+i*m for r in hits for i in range(f)}
        m*=f
        for q,d in tests:
            assert (q in prefix or q==11503) and m%d==0 and pow(2,d,q)==1
            values={a%q for a in vals[:q]}
            hits={x for x in hits if pow(2,x,q) in values}
        if f in (71,73,79) or m==lcm(*range(1,82)):
            if f==1:
                assert hits==LABELS
            else:
                assert hits==LABELS|{Z81%m}
                path.append([str(m),str(Z81%m)])
    assert len(path)==4 and hits==LABELS and m==lcm(*range(1,82))
    Q=lcm(*range(1,71))
    old=16+18*Q
    assert [(pow(2,old+j*Q*71,11503)) for j in range(3)]==[10441,2387,10178]
    assert not values.intersection([10441,2387,10178])
    # A single concrete pair for every earlier prime, including all primes
    # not selected for any of the elimination tables.
    special={q:i for q,i,d in w}
    assert list(special)==[q for q in prefix if (q-1)%71==0]
    L=lcm(*(q-1 for q in prefix if q not in special))
    assert gcd(L,71)==1
    t=L*((18*pow(L,-1,71))%71)
    b=16+Q*t
    n,period=0,1
    for q in prefix:
        desired=special.get(q,16)
        n+=period*((desired-n)*pow(period,-1,q)%q)
        period*=q
    v=ways(n)
    assert all(v%q==pow(2,b,q) for q in prefix)
    assert all(b%lcm(*range(1,k+1))==Z81%lcm(*range(1,k+1)) for k in range(71,83))
    assert v%11503!=pow(2,b,11503)
    assert v.bit_length()!=b+1
    print("All 12 endpoints: exactly 19 candidates before 11503, then 18.")
    print("One row, one exponent, all 1381 tests. Bit lengths",n.bit_length(),b.bit_length())
    print("At the next prime the count and target return",v%11503,pow(2,b,11503))
    return {"n":hex(n),"b":hex(b),"lastCount":v%11503,"lastPower":pow(2,b,11503),"path":path}


def snapshots():
    rows=profile()
    recs=records(rows)
    inspect(rows)
    pair=vary()
    table="const records="+json.dumps(recs,separators=(',',':'))+";\n"
    table+="const sample='"+str(PICK)+"';\nconst lifted="+json.dumps(pair["path"],separators=(',',':'))+";\n"
    return {"readings.js":table,"pair.json":json.dumps(pair,indent=2)+"\n"}


if __name__=="__main__":
    for name,s in snapshots().items():
        assert (ROOT/name).read_bytes()==s.encode(),name
    print("PASS #147 + #149. Exact integer cross-check and both portable data files.")
