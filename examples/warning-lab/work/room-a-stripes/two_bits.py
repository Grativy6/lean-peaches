"""Exact local rule for addresses A=2^q+2^r with r>=1.
Checked ranges and external steps are specified in MIRROR.md.
"""
from math import comb, lcm
from fractions import Fraction as F
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json,sys

import parity_check as verifier
import shallow

HERE=Path(__file__).resolve()
ROOT=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes"
TABLE=ROOT/"frequency-verified/frequency.json"
OUT=ROOT/"mirror.json"


def require(cond,why):
    if not cond:
        raise ArithmeticError(why)


def v(x):
    require(x!=0,"zero order")
    return (x&-x).bit_length()-1


def residue(a,k,p):
    # 2^q H_a(k) through p bits. In every call either k<a or p<=a.
    q=a.bit_length()-1
    require(k<a or p<=a,"tail precision")
    M=1<<p
    ans=0
    falling=1
    divisor=1
    for i in range(min(k+1,p)):
        if i==a:
            continue
        if i:
            falling=(-falling*(k+1-i))%M
            divisor=(divisor*(i>>v(i)))%M
        gap=a-i
        h=v(gap)
        # i-v(i!) is the number of one-bits of i.
        c=q-h+i.bit_count()
        if i+q-h<p:
            require(c>=0,("shift",a,k,i,p))
            ans+=falling*pow(divisor*(gap>>h),-1,M)<<c
    return ans%M


def verify_initial(a,k,p):
    # Independent calculation at the one chosen input in each class.
    # Enough to verify its order. Uniqueness follows from the isometry.
    require(0<=k<a,"initial term")
    n=min(k+1,p)
    denominator=lcm(*(a-i for i in range(n)))
    s=sum((-2)**i*comb(k,i)*(denominator//(a-i)) for i in range(n))
    return v(s)-v(denominator)+a.bit_length()-1


def higher(a,b,n,end,offset):
    # Lift the zero test from n bits to end. The exact final test is
    # independent of which intermediate secant steps succeeded.
    require(0<=b<1<<n and end>=n,("word",b,n,end))
    while n<end:
        size=min(end,max(n+1,2*n-offset))
        while True:
            x=residue(a,b,size+offset)
            y=residue(a,b+(1<<n),size+offset)
            require(not x%(1<<(n+offset)) and v(y-x)==n+offset,"slope")
            units=1<<(size-n)
            step=(-(x>>(n+offset))*pow((y-x)>>(n+offset),-1,units))%units
            c=b+(step<<n)
            if not residue(a,c,size+offset):
                break
            require(size>n+1,"unresolved")
            size=n+1
        n,b=size,c
    require(not residue(a,b,n+offset),"final lift")
    return b


def initial(q,r,b):
    j=1<<r
    a=(1<<q)+j
    require(1<=r and q>=j+r and 0<=b<j,"range")
    B=higher(a,b,q-j,q,j-r)
    require(v(B-b)==q-j and B>=j,"wrong bit")
    prec=3*q+5
    t=v(residue(a,B,prec))-j+r
    require(t+j-r==verify_initial(a,B,prec),"common denominator")
    require(q<=t<(1<<q)+q-2*j,("room",q,r,b,B,t))
    if q>=2*j+r-1:
        coeff=sum(comb(j,i) for i in range(b+1))
        require(B==b+(coeff<<(q-j)) and t==2*(q-j)-r+1,"closed form")
    d,odd=divmod((1<<q)+t+q,2)
    N=d+odd-j
    require(t<N and q+2<=d and d+j+1<=(1<<q)+q,"depth")
    return B,t,d,odd,N


def unit(n,p):
    require(v(n)==p,"unit")
    return (n>>p)%4


def labels(q,r,b):
    j=1<<r
    a=(1<<q)+j
    B,t,d,eps,N=initial(q,r,b)
    k0=higher(a,B,q,N,j-r)
    require(v(k0-B)==t,"constant not settled")
    C=(1<<q)+t-r
    e=N if eps else N+2
    for h in range(1 if eps else 4):
        k=k0+(h<<N)
        if eps:
            form=1
        else:
            H=residue(a,k,d-r+2)
            require(H%(1<<(d-r))==0,"regular value")
            lin=H>>(d-r)
            form=(unit(((-2)**a)*comb(k,a),C)+lin-
                  unit(((-2)**j)*comb(k,j),q-r))%4
        yield k,e,a,d,2 if form else 0,C,eps,form


def check_disk(row,counter,trail):
    k,e,a,d,loss,C,eps,form=row
    order=C-eps
    # The retained triple can change its lower coefficients, so check
    # both extensions where necessary even though the last index agrees.
    right=3 if not loss else 1
    hr=order+(3 if not loss else 2 if form==2 else 1)
    for u,n,mu,L in ((a,d,order,2),(a,d+1,C,0),(a+(1<<d),d+1,hr,right)):
        bits=e+int(right==3 and u!=a)
        for x in range(k,1<<bits,1<<e):
            tag=verifier.check_row(u,n,x,bits,mu,L)
            counter[str(tag)]+=1
            verifier.binomial.cache_clear()
            trail.update(f"{u} {n} {x} {bits} {mu} {L}\n".encode())


def small_rows():
    rows=[]
    for r in range(1,5):
        j=1<<r
        for q in range(j+r,32):
            for b in range(j):
                B,t,d,eps,N=initial(q,r,b)
                rows.append([q,r,b,B,t,d,eps,N])
    lookup={(q,r,b):(B,t) for q,r,b,B,t,*_ in rows}
    require(len(rows)==522,"small table")
    for q,r,b,B,t,*_ in rows:
        j=1<<r
        require(lookup[q,r,j-1-b]==((1<<q)+j-1-B,t),"reflection")
    return rows


def coalesce(rows):
    out=set()
    for b,e,a,d in rows:
        while e>0 and (b^(1<<(e-1)),e,a,d) in out:
            out.remove((b^(1<<(e-1)),e,a,d))
            e-=1
            b%=1<<e
        require((b,e,a,d) not in out,"duplicate word")
        out.add((b,e,a,d))
    return sorted(out)


def run():
    early=small_rows()
    old=json.loads(TABLE.read_bytes())
    prior=[(b,e,a,d) for b,e,a,d in old["losses"] if a.bit_count()==2]
    stats=Counter()
    trail=sha256()
    allrows=[]
    summary=[]
    for q in range(3,10):
        for r in range(1,q):
            j=1<<r
            if q<j+r:
                continue
            a=(1<<q)+j
            rows=[]
            for b in range(j):
                sub=list(labels(q,r,b))
                require(sum(z[4] for z in sub)==(2 if len(sub)==1 else 6),"count")
                for z in sub:
                    check_disk(z,stats,trail)
                rows.extend(sub)
            index={(z[0],z[1]):z[3:5] for z in rows}
            for k,e,addr,d,loss,*_ in rows:
                require(index[(a-1-k)%(1<<e),e]==(d,loss),"reflection mismatch")
            mass=sum(F(1,1<<e) for k,e,a,d,loss,*_ in rows if loss)
            summary.append([a,sorted({z[3] for z in rows}),len(rows),str(mass)])
            allrows.extend(rows)
    check=[z[:4] for z in allrows if z[3]<=71 and z[4]]
    require(coalesce(check)==coalesce(prior),"census disagreement")
    odd=[]
    for q in range(2,8):
        a=(1<<q)+1
        d=(1<<q)+q-1
        k=(1<<(q-1))+(1<<(d-1))
        # At a central word the linear and constant costs can coincide.
        # Subdivide all three cells and verify each higher-digit class.
        require(d>=q+2,"central")
        for u,n,mu,L in ((a,d,2*d-q,2),(a,d+1,2*d-q,0),
                         (a+(1<<d),d+1,2*d-q+3,3)):
            for h in range(8):
                x=k+(h<<d)
                tag=verifier.check_row(u,n,x,d+3,mu,L)
                stats[str(tag)]+=1
                verifier.binomial.cache_clear()
                trail.update(f"{u} {n} {x} {d+3} {mu} {L}\n".encode())
        odd.append([a,d,k])
    shallow_report=shallow.run()
    require(all(z==0 for d,n,z in shallow_report["counts"]),"small levels")
    return dict(scope="Finite input and disk checks. See MIRROR.md for the universal argument.",
                small_columns=["q","r","b","B","u","d","epsilon","N"],small=early,
                class_columns=["residue","bits","address","depth","loss","constant_order","epsilon","Q1_mod4_if_epsilon_zero_else_odd_flag"],
                classes=allrows,summary=summary,prior_count=len(prior),prior_after_join=len(coalesce(prior)),
                odd_columns=["address","depth","remainder_at_depth"],central=odd,
                samples=dict(stats),trace=trail.hexdigest(),shallow=shallow_report["counts"],
                sources={str(p.relative_to(HERE.parents[2])):sha256(p.read_bytes()).hexdigest()
                    for p in (HERE,Path(verifier.__file__),Path(verifier.parity.__file__),
                              Path(shallow.__file__),TABLE)})


if __name__=="__main__":
    record=run()
    print(record["summary"],record["samples"],record["prior_count"])
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as f:
            f.write(json.dumps(record,indent=2)+"\n")
    else:
        require(sys.argv[1:]==[] and json.loads(OUT.read_bytes())==json.loads(json.dumps(record)),"changed record")
