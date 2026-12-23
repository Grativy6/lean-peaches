"""Compare the Lean stream against direct integer counts, lcm and inverse searches."""
from argparse import ArgumentParser
from hashlib import sha256
from math import comb,prod,factorial,lcm,gcd,isqrt
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
EXAMPLES=[(7,27),(2,90),(3,23),(16,52),(17,55),(42,137),(16,3136),
          (17,14161),(7,6704088313500305334978617),(137,417)]
CUTS=[(2,7),(3,5),(5,9),(7,13),(9,17),(11,21),(13,25),(16,33),
      (17,33),(19,37),(21,41),(23,45),(31,61),(42,48)]
BACK=[(2,12),(3,11),(7,20),(7,565),(16,44),(17,46),(42,119)]

def need(p,msg):
    if not p:raise ValueError(msg)

def csv(name,*values):
    return name+" "+",".join(map(str,values))

def total(k,n):
    return sum(comb(n,j) for j in range(min(k,n)+1))

def hit(k,n):
    return n>k and total(k,n).bit_count()==1

def price(k,n):
    L=lcm(*range(1,k+1))
    G=prod(gcd(t,L) for t in range(n-k,n+1))
    h,r=divmod(factorial(k)*L,G)
    need(h and not r,("ratio",k,n))
    return L,h

def shade(k,t):
    # Move backward by Pascal addition, independently of the closed form.
    v=[1]*(k+1)
    for _ in range(t):
        for i in range(1,k+1):v[i]-=v[i-1]
    return v[k]

def inspect(k,n):
    T=comb(n,k);L,H=price(k,n)
    S=total(k,n)
    g=n+1-2*k
    W=(k*T-1)//g
    B=T.bit_length()
    need(T<S<=T+W and comb(n+1,k)<S<comb(n+2,k),("interval",k,n))
    A=next(a for a in range(2*k+1) if lcm(*range(n-k,n+a+1))//L>=W)
    need(all(L*(S-2**r)%(n-r)==0 for r in range(k+1)),("positive",k,n))
    steps=[]
    out=[csv('case',k,n,T,W,S,L,H,A,A,B,int(hit(k,n)))]
    gain=1
    for a in range(A+2):
        M=lcm(*range(n-k,n+a+1))
        D,r=divmod(M,L)
        need(r==0 and D>0,"spacing")
        count=(W+D-1)//D
        lower=(S-(T+1))//D
        upper=(T+W-S)//D
        options=lower+upper+1
        start=S-lower*D
        side=shade(k,a)
        cost=k*L
        unit=(n-k)*g*H*gain
        calc=(cost+unit-1)//unit
        need(L*(S-side)%(n+a)==0 and calc==count and count-options in (0,1),"receipt")
        p=n+a+1
        jump=p//gcd(p,M)
        need(jump==p//gcd(p,lcm(*range(1,k+a+2))),"jump")
        steps.append([a,D,count,options,calc,start,jump,side])
        out.append(csv('step',*steps[-1]))
        gain*=jump
    return out

def address(k,d,b):
    # First m with C(m+1,k)>2^b found by ordinary bisection.
    lo,hi=0,2**d-1
    while lo<hi:
        mid=(lo+hi+1)//2
        if comb(mid+1,k)<=2**b:lo=mid
        else:hi=mid-1
    return lo

def check_windows(k,d):
    out=[]
    for b in range(2*k+1,k*d+1):
        n=address(k,d,b)
        if n>2*k+1 and total(k,n)==1<<b:out.append(n)
    if d<=13:
        need(out==[n for n in range(2*k+2,1<<d) if hit(k,n)],"window")
    return out

def census(k):
    L=lcm(*range(1,k+1))
    threshold=isqrt(k*L)+3*k+1
    while (threshold-k-1)*(threshold-2*k)>=k*L:threshold-=1
    need((threshold-k)*(threshold+1-2*k)>=k*L,"crossing")
    wide=[];ambiguous=[]
    for n in range(3*k+1,threshold):
        T=comb(n,k);D=lcm(*range(n-k,n+1))//L;g=n+1-2*k
        W=(k*T-1)//g
        amount=(W+D-1)//D
        L,H=price(k,n)
        unit=(n-k)*g*H
        need(amount==(k*L+unit-1)//unit,"state count")
        if amount==1:continue
        S=total(k,n)
        uses=1+(S-T-1)//D+(T+W-S)//D
        wide.append([n,amount,uses,H])
        if uses>1:ambiguous.append(n)
    limit=wide[-1][0]
    need(limit==ambiguous[-1] and limit=={16:3136,17:14161}[k],"last unresolved")
    need(all((comb(limit,i)%comb(k,i))==0 for i in range(k+1)),"aligned row")
    need((threshold-1)//k-limit//k==17,"multiples")
    return dict(k=k,threshold=threshold,wide=wide,actual=len(ambiguous))

def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--lean',type=Path)
    cli.add_argument('--save',type=Path)
    args=cli.parse_args()
    stream=[]
    for k,n in EXAMPLES:stream.extend(inspect(k,n))
    tests=0
    for k,d in CUTS:
        xs=check_windows(k,d)
        tests+=k*(d-2)
        stream.append(csv("list",k,d,k*(d-2),*xs))
    for k,b in BACK:stream.append(csv("back",k,b,address(k,b+1,b)))
    for k in range(13):
        stream.append(csv("small",k,*[n for n in range(129) if hit(k,n)]))
    raw=('\n'.join(stream)+'\n').encode("ascii")
    if args.lean:need(args.lean.read_bytes()==raw,"mismatched Lean transcript")
    print("PASS",len(EXAMPLES),"records,",tests,"exponents,",len(BACK),"reverse controls,",
          13*129,"direct decisions, Lean transcript" if args.lean else "direct decisions")
    data=dict(trace=sha256(raw).hexdigest(),levels=[census(16),census(17)])
    for s in data["levels"]:
        print("allowance",s['k'],"through",s['threshold']-1,"wide",len(s['wide']),
              "actual",s['actual'],"last",s['wide'][-1])
    clocks=[(m,27%m,next(i for i in range(1,m+1) if pow(2,i,m)==1%m))
        for m in range(1,28) if gcd(m,2*factorial(7))==1 and 27%m<=7]
    need(clocks==[(1,0,1),(11,5,10),(13,1,12),(23,4,11)],"clocks")
    need([b for b in range(660) if all((b-r)%p==0 for _,r,p in clocks)]==[565],"565")
    print("PASS all speaking clocks and 660 exponent residues",data['trace'])
    if args.save:
        with args.save.open('x') as f:json.dump(data,f,separators=(',',':'));f.write('\n')
    if (ROOT/'cases.json').exists():
        need(data==json.loads((ROOT/'cases.json').read_bytes()),"saved data")

if __name__=="__main__":main()
