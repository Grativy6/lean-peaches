"""Small analogues of the single-pole lift. Prove no statement by incomplete counts.
r=1,2,3 are executable controls only. The paper proof uses r>=5.
"""
from math import comb
from pathlib import Path
import json,sys
from fractions import Fraction

def check(ok,what):
    if not ok:
        raise ArithmeticError(what)


def order(n):
    if not n:raise ZeroDivisionError('order of zero')
    return (n&-n).bit_length()-1


def direct(a,b):
    # This small step really sums ordinary binomial coefficients.
    h=Fraction((-1)**b*sum(comb(a,i) for i in range(b+1)),a*comb(a-1,b))
    return order(h.numerator)-order(h.denominator)


def lift(r,base):
    check(1<=r<=3 and 0<=base<2**r,'exercise only')
    J=1<<r
    L=J+r
    A=(1<<L)+J
    b=base
    for n in range(r,L):
        # Both candidates are ordinary indices below A.
        scores=[direct(A,b),direct(A,b+2**n)]
        check(min(scores)==n-2*r and max(scores)>n-2*r,('low bit',n))
        if scores[0]==n-2*r:b+=2**n
    t=direct(A,b)+2*r
    check(L<=t<A-2*J+r,'room')
    d,odd=divmod(A+t+r,2)
    N=d+odd-J
    check(t<N,'adjustable high bit')
    # Compute H to N-2r+1 bits. Indices above stop cannot enter,
    # since i>A has i-v2(A-i)>=i/2, and i<A has v2(A-i)<=L.
    p=N-2*r+1
    stop=p+L
    check(stop<A,'control truncation')
    check(A//2>=p,'distant terms')
    m=1<<stop
    den=[pow(i>>order(i),-1,m) for i in range(1,stop+1)]
    terms=[]
    for i in range(stop+1):
        s=order(A-i)
        terms.append((L-s+i,pow((A-i)>>s,-1,m)))
    def low(k):
        out=terms[0][1]<<(L-r)
        unit=1
        val=0
        for i in range(1,min(stop,k)+1):
            z=k+1-i
            w=order(z)
            val+=w-order(i)
            unit=-unit*(z>>w)*den[i-1]%m
            shift,u=terms[i]
            if shift+val<stop:
                out+=(u*unit)<<(shift+val)
        return out%m
    k=b
    for n in range(L,N+1):
        price=n-2*r+L
        x=low(k)
        check(x%(1<<price)==0,'lost prefix')
        if (x>>price & 1)!=(n==N):k+=1<<n
    check(low(k)==1<<(stop-1),'target order')
    check(k%J==base and (k>>L)&-(k>>L)==1<<(t-L),'weight bit')
    check(k.bit_length()<=d,'unique pole representative')
    return dict(r=r,J=J,L=L,A=A,base=base,B=b,t=t,d=d,N=N,parity=odd,
                k=k,mu=2*d-J-2*r,bits=N+1)


def audit(row):
    # Direct integer recurrence for the weights without division mod 2^m.
    # Account separately for the omitted part of each tail.
    k=row['k']
    a=row['A']
    d=row['d']
    mu=row['mu']
    odd=row['parity']
    check(a<2**d and k<2**d,'representative domain')
    check(3*(d-row['L'])>mu or row['r']==1,'tail estimate')
    upto=max(a,mu+3)
    w=1
    # Common nonzero denominator clearing all terms up to the cutoff.
    from math import lcm
    denom=lcm(*(abs(a-i) for i in range(upto+1) if i!=a))
    orderden=order(denom)
    total1=0; total2=0; floor=10**9
    for i in range(upto+1):
        if i==a:
            check(order(w)==mu+odd,'weight at A')
        else:
            u=denom//(a-i)
            # Reduce the exact signed weight only after its integer update.
            z=w%(1<<(mu+2+2*orderden))
            total1+=z*u
            total2+=z*u*u
            floor=min(floor,i+3*(d-order(a-i)))
        w=w*(-2)*(k-i)//(i+1)
    h1=order(total1)-orderden
    h2=order(total2)-2*orderden
    check(d+h1==mu+odd and 2*d+h2==mu and floor>mu,('wrong leading terms',row))
    row.update(regularOrder=h1,secondOrder=h2,tailFloor=min(floor,upto+1))
    if odd:check(floor>mu and d+1+h1>mu+1 and 2*(d+1)+h2>mu+1,'left child')
    # Confirm the lower-bit seed matches the earlier class, if used.
    if row['r']==3:check(k%64==46,'second independent loss')
    print('PASS seed',row['r'],row['base'],'A',a,'depth',d,'k mod 2^'+str(row['N']+1),str(k)[:36],
          'order triple',mu+odd,d+h1,2*d+h2,flush=True)
    return row


if __name__=='__main__':
    rows=[audit(lift(r,base)) for r in [1,2] for base in range(2**r)]
    rows.append(audit(lift(3,6)))
    file=Path(__file__).resolve().parents[2]/'receipt-archives/2026-12-22-room-a-stripes/lifts.json'
    if sys.argv[1:]==['--record']:
        with file.open('x') as out:out.write(json.dumps(rows,indent=2)+'\n')
    elif file.exists():check(json.loads(file.read_bytes())==rows,'different lifts')
