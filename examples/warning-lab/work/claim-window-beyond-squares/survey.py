"""Independent finite checks for the factor motions, sieve and scale calculations."""
from fractions import Fraction as F
from math import isqrt, gcd, comb
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
def need(ok,msg):
    if not ok:raise ArithmeticError(msg)

def divs(n):
    return [d for d in range(1,n+1) if n%d==0]

def mu(n):
    v=1
    for p in range(2,n+1):
        if n%p:continue
        n//=p
        if n%p==0:return 0
        v=-v
    return v

def phi(n):
    return sum(gcd(i,n)==1 for i in range(n))

def table(z):
    D=range(1,z+1)
    T=sum(F(mu(d)**2,d) for d in D)
    W={a:sum(F(mu(d)*mu(d//a),d) for d in D if d%a==0) for a in D}
    need(W[1]==T,('first',z))
    for j in D:
        need(sum(W[a] for a in D if a%j==0)==F(mu(j),j),('inversion',j))
    P=sum(gcd(a,b)*W[a]*W[b] for a in D for b in D)
    diag=sum(F(phi(d)*mu(d)**2,d*d) for d in D)
    need(P==diag<=T,('diagonal',z))
    cost=sum(abs(a*W[a]) for a in D)**2
    values=[]
    for n in range(1,194):
        raw=sum(a*W[a] for a in D if n%a==0)
        # Rebuild from common divisors without using the assembled weights.
        other=sum(F(mu(j),j)*sum(a*mu(j//a) for a in divs(gcd(n,j))) for j in D)
        need(raw==other,('same',n,z))
        if n>z and len(divs(n))==2:need(raw==T,('prime',n,z))
        values.append(raw)
    for lo in (0,7,16,32,64,100):
        for length in (0,1,4,17,42,64):
            actual=sum(v*v for v in values[lo:lo+length])
            need(actual<=length*T+cost,('interval',lo,length,z))
    probes=values[64:128]
    total=sum(v*v for v in probes)/(T*T)
    need(sum(len(divs(n))==2 for n in range(65,129))<=total,('upper',z))
    return dict(z=z,T=str(T),total=str(total),bound=total.numerator//total.denominator,
        raw=[str(v) for v in probes],square=[float((v/T)**2) for v in probes])

def factors(m,j):
    pairs=[(x,(m-1)//x) for x in range(j+1,isqrt(m-1)+1) if x*((m-1)//x)>=m-j]
    slow=sorted((x,n//x) for n in range(m-j,m)
                for x in range(j+1,isqrt(n)+1) if n%x==0)
    need(pairs==slow,('pairs',m,j))
    if not pairs:return [],0
    seen={}
    for a,(x,u) in enumerate(pairs):
        for y,v in pairs[a+1:]:
            h,l,g=y-x,u-v,y*v-x*u
            need(l>0 and -j<g<j and g==h*u-y*l,('move',x,y,m,j))
            need((h,l,g) not in seen,('collision',x,y,m,j))
            seen[h,l,g]=x
    return pairs,len(seen)

def cases():
    examples=[]
    for m,j,h,l in [(2025,17,1,4),(1024,16,1,2),(4096,32,1,2),(1806,17,1,2),(2329,17,1,4)]:
        pairs,_=factors(m,j)
        moves=[[x,u,x+h,u-l,(x+h)*(u-l)-x*u] for x,u in pairs if (x+h,u-l) in pairs]
        need(len(moves)>=3,('ties',m))
        examples.append(dict(m=m,j=j,h=h,l=l,pairs=pairs,moves=moves))
    return examples

def survey():
    checks=motions=0
    for m in range(80,5001,3):
        for j in [1,3,8,12,17,22,29,32]:
            _,size=factors(m,j)
            checks+=1
            motions+=size
    print('PASS',checks,'bands and',motions,'ordered moves with first coordinate increasing')
    for t in range(1,1000001):
        s=t.bit_length()//2 if t.bit_length()%2==0 else (t.bit_length()+1)//2
        need(4**(s-1)<=t<4**s,t)
        need(8+2*s+12*10*(16+2*s)==1928+242*s,t)
    print('PASS one million target multipliers and their dyadic steps')
    for k in range(1,49):
        for n in range(1,513):
            c=sum(comb(n,i) for i in range(k+1))
            if n<=k or n==2*k+1 or c&(c-1):continue
            need(k**242*n.bit_length()<(2**47*n)**121,(n,k))
            need((k==1 and (n+1)&n==0) or (k,n) in ((2,90),(3,23)),('extra',n,k))
    print('PASS 24,576 finite binomial counts with the 7, 23 and 90 controls retained')

if __name__=='__main__':
    survey()
    data=dict(pairs=cases(),primes=[n for n in range(65,129) if len(divs(n))==2],
              sieve=[table(n) for n in (4,8,16,32,64)])
    for row in data['sieve']:print('Sieve',row['z'],row['T'],row['bound'])
    out=json.dumps(data,indent=1)+'\n'
    path=ROOT/'cells.json'
    if not path.exists():
        with path.open('xb') as f:f.write(out.encode())
    need(path.read_bytes()==out.encode(),'display data differs')
    print('PASS exact fractions and both ways of calculating the five panels')
