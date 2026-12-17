"""Integer intervals for the two observations in Demo.pair. No floating point."""
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess as sp

def need(test,message):
    if not test:
        raise ValueError(message)


D,Q=9239,18480
N=D*D
PREC=52
U=10**PREC
K=56
QUESTION="is-the-prime-9239"


def ceil(a,b):
    return -((-a)//b)


def series(a,b):
    # log((b+a)/(b-a)) = 2 sum (a/b)^(2j+1)/(2j+1).
    need(0<=3*a<=b and b>0,"series radius")
    c,d=a,b
    lo=hi=0
    for j in range(K):
        den=(2*j+1)*d
        lo+=2*U*c//den
        hi+=ceil(2*U*c,den)
        c*=a*a
        d*=b*b
    hi+=ceil(2*U*c*b*b,(2*K+1)*d*(b*b-a*a))
    return lo,hi


@lru_cache(None)
def ln(n):
    need(n>0,n)
    k=n.bit_length()-1
    t=2**k
    a,b=series(1,3)
    c,d=series(n-t,n+t)
    return k*a+c,k*b+d


def base(n):
    if n<2:
        return None
    p=next((p for p in range(2,isqrt(n)+1) if n%p==0),n)
    while n%p==0:
        n//=p
    return p if n==1 else None


def support():
    need(base(D)==D and D%Q==Q//2-1,"legal prime")
    terms=[]
    for n in range(1,N+1,Q):
        p=base(n)
        if not p:
            continue
        sign=pow(n,(D-1)//2,D)
        need(sign in (0,1,D-1),"Euler")
        c=1 if not sign else (2 if sign==D-1 else 0)
        if c:
            terms.append((n,p,c))
    need(terms[-1]==(N,D,1) and all(n<N and c==2 for n,p,c in terms[:-1]),"square")
    return terms


def value(x,terms,phi):
    # R(1)-R(x)=log(x)/phi(q)-F(x). The possible endpoint at x has weight zero.
    lo,hi=ln(x)
    lo,hi=lo//phi,ceil(hi,phi)
    for n,p,c in terms:
        a,b=ln(p)
        need(n<=x and x<=N+1,"range")
        factor=c*(x-n)
        lo-=ceil(factor*b,n*x)
        hi-=factor*a//(n*x)
    need(0<lo<=hi and hi-lo<10**10,"outward rounding")
    return lo,hi


def rounded(pair,places):
    # Certify strict containment in the nearest decimal's cell (no tie rule needed).
    a,b=pair
    t=10**(PREC-places)
    x=(2*a+t)//(2*t)
    need((2*x-1)*t<2*a<=2*b<(2*x+1)*t,"rounding unresolved")
    s=str(x).zfill(places+1)
    return s[:-places]+"."+s[-places:]


def readings():
    phi=sum(gcd(i,Q)==1 for i in range(Q))
    need(phi==3840,"totient")
    terms=support()
    old=value(N,terms,phi)
    main=value(N+1,terms,phi)
    other=value(N+1,terms[:-1],phi)
    a,b=ln(D)
    jump=(a//(N*(N+1)),ceil(b,N*(N+1)))
    need(other[0]>main[1] and other[0]-main[1]<=jump[0]<=jump[1]<=other[1]-main[0],
         "gap formula")
    need(rounded(main,14)==rounded(other,14) and rounded(main,15)!=rounded(other,15),
         "wrong transition")
    return dict(d=D,q=Q,phi=phi,square=N,terms=K,unit="1e-"+str(PREC),
                candidates=len(range(1,N+1,Q)),prior_hits=len(terms)-1,
                through_square=list(old),at_next=list(main),alternative=list(other),jump=list(jump))


def reports(reader=None,saved=None):
    info=readings()
    out={}
    with TemporaryDirectory(prefix="square-reader-") as d:
        for k,pairs,places,width in [
            ("at-square",[info["through_square"]]*2,24,1),
            ("after-14",[info["at_next"],info["alternative"]],14,1),
            ("after-15",[info["at_next"],info["alternative"]],15,0)]:
            cases=[dict(id=i,reading=rounded(pair,places),answers={QUESTION:y}) for (i,y),pair
                   in zip([("base","yes"),("later-prime","no")],pairs)]
            board=dict(questions=[QUESTION],states=cases)
            if reader:
                file=Path(d)/"test.json"
                file.write_text(json.dumps(board),encoding="utf-8")
                rep=json.loads(sp.check_output([str(reader),"--receipt",str(file),QUESTION]))
            else:
                need(saved[k]["board"]==board,k)
                rep=saved[k]["report"]
            need(rep["states"]==2 and rep["fixed_width_bits"]==width and
                 rep["reachable_readings"]==2-width and rep["question"]==QUESTION,k)
            table={r["reading"]:r["answers_in_label_order"] for r in rep["decoder"]}
            byid={s["id"]:s for s in cases}
            for rec in rep["receipts"]:
                state=byid.pop(rec["state"])
                text=state["reading"]
                need(text==rec["reading"] and 0<=rec["label"]<len(table[text]) and
                     table[text][rec["label"]]==state["answers"][QUESTION],"wrong prime")
            need(not byid,"missing receipt")
            out[k]=dict(board=board,report=rep)
    return out


if __name__=="__main__":
    print(json.dumps(readings(),indent=2))
