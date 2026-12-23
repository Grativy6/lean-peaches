"""Recompute the finite cases by lifting the cleared polynomial with its derivative.
Use only the Python standard library. No table of branches is read by this calculation.
"""
from collections import Counter
from pathlib import Path
from math import comb,factorial,gcd
import argparse, hashlib, json
ROOT=Path(__file__).resolve().parent

def check(p,*args):
    if not p:raise ValueError(args)

def order(x):
    check(x,"zero")
    return (x&-x).bit_length()-1

def count(n,k):
    return sum(comb(n,j) for j in range(k+1))

def branches(k):
    p=k.bit_length()-1
    todo=[(r,0) for r in range(1<<p)]
    result=[]
    while todo:
        r,a=todo.pop()
        x=count(r,k)
        t=r+(1<<(p+a))
        v=order(count(t,k)-x)
        if x%(1<<min(32,v,2*a+2)):continue
        if a<=v<=2*a and v<=32:
            result.append((r,a,v))
        else:
            check(a<32,k,r,a)
            todo.extend([(t,a+1),(r,a+1)])
    return sorted(result)

def polynomial(k):
    coeff=[1]
    prod=[1]
    for i in range(k):
        prod=[j-i*t for t,j in zip(prod+[0],[0]+prod)]
        coeff=[(i+1)*a+b for a,b in zip(coeff+[0],prod)]
    deriv=[i*t for i,t in enumerate(coeff) if i]
    check(coeff[-1]==1 and coeff[0]==factorial(k),k)
    return coeff[::-1],deriv[::-1]

def val(coeff,x,mask):
    n=0
    for a in coeff:n=(n*x+a)&mask
    return n

def inv(x,p):
    check(x&1,"odd")
    a,b=1,1
    while b<p:
        b=min(2*b,p)
        a=(a*(2-x*a))&((1<<b)-1)
    return a

def last(k,P,D,r,a,v):
    b=k.bit_length()-1+a
    goal=b+(1<<15)-2
    h=order(factorial(k))+v-b
    while b<=h:
        if val(P,r,(1<<(h+b+1))-1):r+=1<<b
        b+=1
    while b<goal:
        nxt=min(goal,2*b-h)
        mask=(1<<(nxt+h))-1
        f,g=val(P,r,mask), val(D,r,mask)
        check(f%(1<<(h+b))==0 and order(g)==h,k,a,b)
        z=(-(f>>(h+b))*inv(g>>h,nxt-b))&((1<<(nxt-b))-1)
        r+=z<<b
        b=nxt
    check(r<1<<goal and val(P,r,(1<<(h+goal))-1)==0,k,r.bit_length())
    return r

def old(k):
    l=k.bit_length()-1
    w=(l+3)*k
    Q=2*k*(3*w+4)
    d=13*k
    K=(d+1)*(2*l+5)+2
    H=7*K//2+1
    return max(Q+2*w+2,8*K,d+2*H+2*d*(d.bit_length()+2)+3)

def stage(k,n,t):
    m=(1<<t)-1
    r=n%m
    v=count(r,k)%m
    return [t,r,v,int(v>0 and (v&(v-1))==0)]

def run(k,fp,stream):
    rows=branches(k)
    check(len(rows)==k-2*(k==46),k,len(rows))
    p=k.bit_length()-1
    new=(48*p+128)*k+6*p+24
    check(new<=48*k*(p+3) and new*k<=8*old(k) and new<=32766+p,k)
    P,D=polynomial(k)
    for n in range(2*k+2):
        check(val(P,n,-1)==factorial(k)*count(n,k),k,n)
    for t in [17,19,13]:check(gcd((1<<t)-1,factorial(k))==1,k,t)
    groups=Counter()
    rescue=[]
    distinct=set()
    positions={}
    for r,a,v in rows:
        z=last(k,P,D,r,a,v)
        for j in range(15):
            w=p+a+(1<<(j+1))-2
            n=z&((1<<w)-1)
            raw=n.to_bytes((w+7)//8,'little')
            fp.update(raw)
            if stream is not None:positions[r,a,v,j]=raw
            distinct.add(n)
            if n<=k:groups['full']+=1;continue
            if n==2*k+1:groups['half']+=1;continue
            steps=[]
            for t in (17,19,13):
                g=stage(k,n,t)
                steps.append(g)
                if not g[3]:
                    groups[str(t)]+=1
                    if t==13:
                        check(j==3 and steps[0][1]<=k and steps[1][1]<=k and steps[2][1]>k,k,r,j)
                        s=count(n,k)
                        check(s!=1<<(s.bit_length()-1),k,n)
                        for t1,_,remainder,_ in steps:
                            check(s%((1<<t1)-1)==remainder,k,n)
                        rescue.append([n,r,j,s.bit_length(),order(s),steps])
                    break
            else:raise ValueError(('survivor',k,r,a,v,j))
    if stream is not None:
        for _ in range(len(positions)):
            line=next(stream)
            left=line.split(maxsplit=5)
            m,r,a,v,j=map(int,left[:5])
            check(m==k,m,k)
            raw=b''.join(int(x).to_bytes(8,'little') for x in left[5].split())
            ref=positions.pop((r,a,v,j))
            check(len(raw)>=len(ref) and raw[:len(ref)]==ref and not any(raw[len(ref):]),k,r,j)
        check(not positions,k)
    check(sum(groups.values())==len(rows)*15,k)
    return dict(k=k,start=new,old=old(k),branches=len(rows),slots=15*len(rows),
                distinct=len(distinct),counts=[groups[s] for s in ('full','half','17','19','13')],rescue=rescue)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--against',type=Path,help='Optional ordinary output of Emit.lean')
    ap.add_argument('--write',action='store_true',help='Create cells.json once')
    args=ap.parse_args()
    fp=hashlib.sha256()
    stream=args.against.open() if args.against else None
    cases=[]
    for k in range(16,65,2):
        result=run(k,fp,stream)
        print(k,result['branches'],result['slots'],result['counts'],flush=True)
        cases.append(result)
    if stream:
        check(next(stream,None)==None,"extra data")
        stream.close()
        print("PASS every bit agrees with Emit.lean")
    survivors=[x for item in cases for x in item['rescue']]
    check(len(survivors)==29,"two tests")
    print("Distinct (allowance, run) pairs",sum(o["distinct"] for o in cases))
    print("All slots",sum(o["slots"] for o in cases),[sum(o["counts"][i] for o in cases) for i in range(5)])
    print("Candidates after two tests",len(survivors),"distinct row numbers",len({a[0] for a in survivors}))
    print("Packed low digits",fp.hexdigest())
    raw=(json.dumps(cases,separators=(',',':'))+'\n').encode()
    out=ROOT/'cells.json'
    if args.write:
        with out.open('xb') as f:f.write(raw)
    check(raw==out.read_bytes(),"cells.json")
    print("PASS independent arithmetic and display data")
if __name__=='__main__':main()
