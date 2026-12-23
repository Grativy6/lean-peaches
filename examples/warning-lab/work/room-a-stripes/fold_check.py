"""Predict all first losses in the 10 mod 128 subtree through depth 70.
Uses the value and derivative on odd inputs and a separate return at 138.
The older traversal is read only for the final comparison.
"""
from fractions import Fraction as F
from hashlib import sha256
from functools import lru_cache
from math import comb
from pathlib import Path
import json,sys

HERE=Path(__file__).resolve()
BASE=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes"
TABLE=BASE/"frequency-verified/frequency.json"
OUT=BASE/"fold.json"
P=144
SHIFT=24
M=1<<(P+SHIFT)


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def v(n):
    return (n&-n).bit_length()-1 if n else P


def coefficients():
    # (-2)^i/i! after extracting its integral powers of two.
    acc=1
    ans=[1]
    for i in range(1,139):
        acc=(-acc*pow(i>>v(i),-1,M))%M
        ans.append((acc<<i.bit_count())%M)
    return ans


SCALE=coefficients()


@lru_cache(1024)
def weights(k):
    falling=1
    vals=[1]
    for i in range(1,139):
        falling=(falling*(k+1-i))%M
        vals.append(falling*SCALE[i]%M)
    return vals


@lru_cache(512)
def cost(y):
    # Include 138 only on the part at distance of order at most five.
    # Its effect near 1 is accounted for separately in extra().
    vals=[]
    for i in range(139 if v(y-1)<=5 else 138):
        z=10+128*y-i
        e=v(z)
        need(e<=12,"denominator")
        inv=pow(z>>e,-1,M)
        vals.append(((inv<<(SHIFT-3-e))%M,(-inv*inv<<(SHIFT+4-2*e))%M))
    return vals


def f(y,k,derivative=False):
    w=weights(k)
    a=sum(w[i]*z[derivative] for i,z in enumerate(cost(y)))%M
    need(a%(1<<SHIFT)==0,("scaling",y,k))
    return a>>SHIFT


def lift(y,b,p):
    # Require 2^p | G(y,k). The gain in the allowance is five bits.
    need(2<=p<=P-2 and b in (59,78),"range")
    k=b
    for t in range(2,p):
        z=f(y,k)
        need(v(z)>=t,("lift",t,y,b))
        if z>>t&1:
            k+=1<<(t+5)
    need(v(f(y,k))>=p and k<1<<(p+5),("result",y,b,p))
    return k


def on_disk(y,b,h):
    r=2*h
    z=lift(y,b,r)
    slope=v(f(y,z,True))
    if slope<h:
        return []
    rows=[]
    for i in range(4):
        k=z+(i<<(r+5))
        # A constant strictly below both the linear and quadratic
        # terms in the child means zero short degree.
        def empty(w):
            return v(f(w,k)) < min(h+1+v(f(w,k,True)),r+2)
        if empty(y) and empty(y+(1<<h)):
            rows.append((k,r+7,10+128*y,7+h))
    need(len(rows)==2,("children",y,b,h,z,slope))
    return rows


def extra():
    z=lift(1,78,69)
    out=[]
    for i in range(4):
        k=z+(i<<74)
        wt=comb(k,138)
        need(v(wt)==4 and v(f(1,k,True))==6,"return order")
        Q=(wt>>4)+(f(1,k)>>69)+(f(1,k,True)>>6)
        if Q%4:
            out.append((k,76,138,70))
    need(len(out)==3,"return size")
    return out


def canonical(rows):
    live=set()
    for x,e,a,d in rows:
        while e and (x^(1<<(e-1)),e,a,d) in live:
            live.remove((x^(1<<(e-1)),e,a,d))
            e-=1
            x%=1<<e
        need((x,e,a,d) not in live,"identical cells")
        live.add((x,e,a,d))
    return sorted(live)


def audit():
    direct=[]
    for k in (59,78,125006):
        u=comb(k,10)
        W=sum((F(16*(-2)**i*comb(k,i),(10-i)**2) for i in range(138) if i!=10),F())
        W8=(W.numerator*pow(W.denominator,-1,8))%8
        for idx in (0,1):
            real=sum((F((-16 if idx else 1)*(-2)**i*comb(k,i),
                         (1 if idx else 8)*(138-i)**(idx+1)) for i in range(138)),F())
            need(real.numerator*pow(real.denominator,-1,1<<P)%(1<<P)==f(1,k,idx),"direct")
        direct.append([k,u%8,W8,v(f(1,k)),v(f(1,k,True))])
    need(direct==[[59,1,3,6,2],[78,1,7,6,6],[125006,1,7,12,6]],"initial")
    trace=sha256()
    hits=[]
    captures=[]
    for b in (59,78):
        words=[1]
        for h in range(1,64):
            live=[]
            for y in words:
                rows=on_disk(y,b,h)
                if rows:
                    live.append(y)
                    hits.extend(rows)
            want=1 if h==1 else 2 if h==2 else 4 if b==78 else 0
            need(len(live)==want,("addresses",b,h,live))
            trace.update(f"{b} {h} {live}\n".encode())
            if h<=8 or h>=61:
                captures.append([b,h,live])
            words=[y+z for y in live for z in (0,1<<h)]
    main=canonical(hits)
    bonus=canonical(extra())
    # Existing class table enters here, after the predictions.
    reference=[z for z in json.loads(TABLE.read_bytes())["losses"]
               if z[2]%128==10 and 7<z[3]<=70]
    need(canonical(reference)==sorted(main+bonus),"old census mismatch")
    for d in range(8,71):
        total=sum(F(1,1<<e) for x,e,a,layer in main if layer==d)
        need(total==(F(1,128) if d==8 else F(1,4**(d-5))),("geometric",d))
    return dict(scope="Split depths 8 to 70 in the subtree at 10 modulo 128, with the first pole return accounted for at depth 70.",
        precision=P,samples=direct,columns=["allowance","U mod 8","W mod 8","v(G(1))","v(G'(1))"],
        live_samples=captures,live_digest=trace.hexdigest(),primary_classes=len(main),
        primary_digest=sha256(repr(main).encode()).hexdigest(),extra=bonus,
        reference_rows=len(reference),sha256={str(p.relative_to(HERE.parents[2])):sha256(p.read_bytes()).hexdigest()
         for p in (TABLE,HERE)})


if __name__=="__main__":
    result=audit()
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as dest:
            dest.write(json.dumps(result,indent=2)+"\n")
    else:
        need(sys.argv[1:]==[] and json.loads(OUT.read_bytes())==json.loads(json.dumps(result)),"changed record")
    print("Matched",result["reference_rows"],"rows, with",result["primary_classes"],"primary classes and",len(result["extra"]),"new ones at 70.")
