"""Test the fresh-index calculation, independently of the 148-leaf tree.
Lift the regular sum with modular arithmetic, then ask the existing integer
product reader to check each proposed full bit class on all three disks.
These are local claims. The sample check does not assign total deficits.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
import json,sys

import parity_check as products

HERE=Path(__file__).resolve()
ROOT=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes"
TABLE=ROOT/"frequency-verified/frequency.json"
REPORT=ROOT/"fresh-pair.json"


def need(flag,detail):
    if not flag:
        raise ArithmeticError(detail)


def v(n):
    need(n!=0,"order of zero")
    return (n&-n).bit_length()-1


def odd(n):
    return n>>v(n)


def curvature(j):
    return sum(((F(1,1<<n)-F(1,1<<j))/n for n in range(1,j)),F())/(1<<j)


def jet_test(j):
    # Compute the unsimplified derivative sums after the tail identity.
    # The comparison is rational and the order is binary.
    b=j-1
    L=[F()]
    harmonic=F()
    for u in range(1,j+1):
        L.append(L[-1]+F(1,u<<u))
        if u<j:
            harmonic+=F(1,u)
    Hx=Hy=F()
    for i in range(j):
        u=j-i
        wt=(-2)**i*comb(b,i)
        Hx-=F(wt,u*u)
        Hy+=F(wt<<u,u)*(F(1,u)-L[u-1])
    derive=F((-2)**j,j)
    alpha=1-F(1,1<<j)
    eta=-(Hx+alpha*Hy+derive*harmonic*alpha**2)/derive
    need(eta==curvature(j) and (eta>0)==(j>1),("second order",j))
    return eta


def parameters(b,m,t):
    need(b>=1 and t>0 and t%2 and m>=3,(b,m,t))
    j=b+1
    A=j+(t<<(m+j))
    eta=jet_test(j)
    offset=b+(((1<<j)-1)*t<<m)
    nextbit=2*(m+j)+v(eta.numerator)-v(eta.denominator)
    need(offset<A<1<<nextbit,("insufficient separation",b,m,t,A,nextbit))
    word=(1<<nextbit)+offset
    C=A+A.bit_count()+(word-A).bit_count()-word.bit_count()
    beta=-m-j-v(j)
    d,eps=divmod(C-beta,2)
    U=C-d
    bits=U+m+v(j)+1
    need(bits>nextbit and U>0,"early digit")
    return A,offset,nextbit,C,d,eps,U,bits


def lift(b,m,t):
    A,B,u,C,d,eps,U,e=parameters(b,m,t)
    j=b+1
    h=v(j)
    q=A.bit_length()-1
    # Compute 2^h H_A modulo 2^p. For i>=p+q, i-v(A-i)+h>=p
    # while i<A. Above A, i-floor(log i)>=p by the checked room.
    need(e-m+q<A and e-m<=A-q-1,"truncation")
    def sample(z,p):
        k=b+(z<<m)
        M=1<<(p+q)
        out=0
        unit=1
        cost=0
        for i in range(min(p+q,k+1)):
            if i:
                factor=k+1-i
                unit=(-unit*odd(factor)*pow(odd(i),-1,M))%M
                cost+=1+v(factor)-v(i)
            need(cost>=i,"integrality")
            gap=A-i
            s=cost+h+q-v(gap)
            if s<p+q:
                out+=(unit*pow(odd(gap),-1,M))<<s
        out%=M
        need(out%(1<<q)==0,"scaled order")
        return out>>q

    target=1<<(U+h)
    z,n=1,1
    need(sample(z,1)==0,"first digit")
    while n<e-m:
        p=min(2*n,e-m)
        a=sample(z,p)
        a1=sample(z+(1<<n),p)
        need(v(a1-a)==n,("slope",n))
        jump=(((target-a)>>n)*pow((a1-a)>>n,-1,1<<(p-n)))%(1<<(p-n))
        z+=jump<<n
        n=p
        need(sample(z,p)==target%(1<<p),("incomplete lift",b,m,t,p))
    k=b+(z<<m)
    need(v(k-B)==u and k%(1<<(u+1))==B+(1<<u),("second bit",b,m,t))
    need(k<1<<e and v(k-b)==m,"residue")
    # Verify exactly as integer products through their claimed common order.
    labels=[]
    for a,layer,mu,L in [(A,d,C-eps,2),(A,d+1,C,0),(A+(1<<d),d+1,C-eps+1,1)]:
        labels.append(products.check_row(a,layer,k,e,mu,L))
        products.binomial.cache_clear()
    return dict(base=b,m=m,t=t,address=A,depth=d,parity=eps,constant_order=C,
                first_representative=B,next_bit=u,linear_order=U,remainder=k,
                bits=e,products=labels)


def audit():
    census=json.loads(TABLE.read_bytes())
    trace=sha256()
    for j in range(1,97):
        trace.update(f"{j} {jet_test(j)}\n".encode())
    cases=[]
    rejected=[]
    for args in [(3,5,1),(4,5,1),(2,5,3)]:
        try:
            parameters(*args)
        except ArithmeticError as err:
            need(err.args[0][0]=="insufficient separation",err)
            rejected.append(list(err.args[0]))
        else:
            raise ArithmeticError(("missing guard",args))
    for b,m,t in ([(1,m,1) for m in range(3,9)]+[(2,5,1),(3,6,1),(1,5,5),(1,6,3),(2,6,3)]):
        row=lift(b,m,t)
        if row["depth"]<=census["through"]:
            hits=[(x,f) for x,f,a,d in census["losses"] if a==row["address"] and
                  d==row["depth"] and f<=row["bits"] and row["remainder"]%(1<<f)==x]
            need(len(hits)==1,("survey",row,hits))
            row["prior_class"]=list(hits[0])
        cases.append(row)
    need(len([z for z in cases if "prior_class" in z])==2,"early controls")
    return dict(scope="Local losses on the entire indicated congruence classes. No total count.",
                exact_jet_checks=96,jet_digest=trace.hexdigest(),rows=cases,rejected=rejected,
                sources={p.name:sha256(p.read_bytes()).hexdigest() for p in
                         (HERE,Path(products.__file__),Path(products.parity.__file__),TABLE)})


if __name__=="__main__":
    data=audit()
    for z in data['rows']:
        print(z['base'],z['m'],z['t'],z['address'],z['depth'],z['bits'],z['products'],z.get('prior_class'))
    if sys.argv[1:]==['--record']:
        with REPORT.open('x') as f:
            f.write(json.dumps(data,indent=2)+'\n')
    else:
        need(sys.argv[1:]==[] and data==json.loads(REPORT.read_bytes()),"receipt mismatch")
