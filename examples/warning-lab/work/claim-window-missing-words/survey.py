"""Independent product expansion and rational square fit. Python standard library only."""
from fractions import Fraction as Q
from math import factorial,comb

def prod(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def eval_at(p,x):
    v=0
    for a in p:v=v*x+a
    return v

def need(ok):
    if not ok:raise ValueError("coefficient control failed")

def row(m):
    k=2*m
    scale=4**m
    p=[0]*(k+1)
    falling=[1]
    for i in range(k+1):
        factor=2**(k-i)*(factorial(k)//factorial(i))
        for j,v in enumerate(falling):p[k-i+j]+=v*factor
        falling=prod(falling,[1,k-3-2*i])
    h=[Q(1)]
    for j in range(1,m+1):
        h.append((Q(p[j])-sum(h[t]*h[j-t] for t in range(1,j)))/2)
    need(all((a*scale).denominator==1 for a in h))
    hh=[int(scale*v) for v in h]
    return hh
import argparse,json
from pathlib import Path
from collections import defaultdict
ROOT=Path(__file__).resolve().parent

def order(n):
    need(n>0)
    return (n&-n).bit_length()-1

def counts(k,n):return sum(comb(n,j) for j in range(k+1))

def inspect(k):
    p=k.bit_length()-1
    H=row(k//2)
    t,L0,cut,match= (10,5,12,27) if k==14 else (27,9,11,90)
    def record(n,L):
        value=eval_at(H,2*n-k+3)
        need(value%(2**(t+1))==2**t)
        return (value//2**(t+1))%(1<<L)
    rows=list(range(2**p))
    visits=[]
    for d in range(1,21):
        period=1<<(p+d)
        rows=sorted(n+i*(period//2) for n in rows for i in [0,1]
            if counts(k,n+i*(period//2))%(1<<d)==0)
        if d<=6:need(rows==[i for i in range(period) if counts(k,i)%(1<<d)==0])
        visits.append(rows)
    def projection(d,l):
        # For widths beyond the exact period each row has several distinct lifts.
        return {r%(1<<l) for r in visits[d-1]}
    stable=visits[-1]
    good=[[len(projection(d,l))*2**max(0,l-p-d) for l in range(1,17)] for d in range(1,21)]
    roots=[len({n%(1<<l) for n in stable}) for l in range(1,17)]
    need(roots[-1]==k-2 and roots.index(k-2)+1==L0)
    fake=[]
    for d,x in enumerate(good,1):
        for l,total in enumerate(x,1):
            equal=(total==k-2)
            exact=(roots[l-1]==k-2 and equal)
            promised=(l>=5 and d>=12 and l<=d-1) if k==14 else (l>=9 and d>=11 and l<=max(9,d-3))
            need(total>=roots[l-1] and exact==promised)
            if equal and not exact:
                labels=projection(d,l)
                real={j%(1<<l) for j in stable}
                missing=sorted(labels-real)
                groups=defaultdict(list)
                for a in sorted({n%(1<<L0) for n in stable}):
                    groups[a%(1<<l)].append(a)
                collisions=[g for g in groups.values() if len(g)>1]
                need(len(real)+len(missing)==total and len(missing)==sum(len(g)-1 for g in collisions))
                need(len(set(record(a,l) for a in labels))==len(labels))
                fake.append(dict(d=d,L=l,missing=missing,labels=[record(a,l) for a in missing],
                    merges=collisions,owners=[record(g[0],l) for g in collisions]))
    expected=([(d,4) for d in range(3,12)] if k==14 else [(5,6),(9,7),(10,7)])
    need([(x["d"],x["L"]) for x in fake]==expected)
    for d in range(1,21):
        # Allow enough address places when the period is below 128.
        need((10%(1<<min(7,p+d)) in projection(d,min(7,p+d)))==(d<cut))
    base=2*k+1
    copy=base+2**match
    A=counts(k,base);B=counts(k,copy)
    need(A==1<<(2*k) and B.bit_length()-1>order(B)>2*k)
    low=record(base,match+1);high=record(copy,match+1)
    need(low^high==2**match)
    need(record(base,L0)==record(copy,L0)==(6 if k==14 else 101))
    # Verify a complete permutation on the shortest reliable alphabet.
    need(len(set(record(a,L0)for a in range(1<<L0)))==1<<L0)
    print('k',k,'states',len(stable),'root projections',roots,'misleading',expected)
    print('first',base,low,'other',copy,high,'v2',order(B),'floor log',B.bit_length()-1)
    return dict(k=k,totals=good,roots=roots,fake=fake,cut=cut,L0=L0,base=base,copy=str(copy),
      match=match,original=str(low),later=str(high),tag=record(base,L0),height=B.bit_length()-1,
      order=order(B),normal=sorted({j%(1<<L0) for j in stable}))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--save',type=Path)
    args=p.parse_args()
    data=[inspect(k) for k in [14,46]]
    if args.save:
        with args.save.open('x')as f:json.dump(data,f,separators=(',',':'));f.write('\n')
    f=ROOT/'cells.json'
    if f.is_file():need(json.loads(f.read_bytes())==data)
    print('PASS 640 settings, 12 deceptive totals, two matched prefixes, 544 short images')
