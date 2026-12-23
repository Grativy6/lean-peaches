"""Exact rational stress test of the two-moment candidate list.
All denominators are cleared by an ordinary lcm or its square. Candidate
depth and payment are computed before reading the local degree checks.
"""
from hashlib import sha256
from math import comb,lcm
from pathlib import Path
from collections import Counter
import json,sys
import local,parity_check

HERE=Path(__file__).resolve()
OUT=HERE.parents[2]/'receipt-archives/2026-12-22-room-a-stripes/seed-control.json'


def check(ok,why):
    if not ok:raise ArithmeticError(why)


def v(n):
    if not n:raise ArithmeticError('valuation of zero')
    return (n&-n).bit_length()-1


def candidates(k):
    M=lcm(*range(1,k+1))
    base=v(M)
    weights=[(-2)**i*comb(k,i) for i in range(k+1)]
    denominators=[0]+[M//i for i in range(1,k+1)]
    denominators+=list(-x for x in denominators[:0:-1])
    squares=[x*x for x in denominators]
    out=[]
    for a in range(k+1):
        V=sum(w*squares[a-i] for i,w in enumerate(weights))
        if not V:continue
        beta=v(V)-2*base
        C=v(weights[a])
        d=(C-beta)//2
        if d<4 or a>(d+1)*(d+2)//2:continue
        H=sum(w*denominators[a-i] for i,w in enumerate(weights))
        if H and v(H)-base<C-d:continue
        if H:check(v(H)-base>=(C+1)//2-max(0,a.bit_length()-1),'precision')
        # Evaluate the actual shortened polynomial at a+2^d by
        # interpolation. No disk labels enter this calculation.
        cut=min(k,(d+1)*(d+2)//2)
        z=a+(1<<d)
        B,P=1,0
        T=0
        for i in range(cut+1):
            P=P*(z-i)+B*weights[i]
            B*=z-i
            T+=d if a==i else v(a-i)
        h=T+d+beta
        check(h>=0 and P%(1<<h)==0,'nonintegral normalized value')
        residue=(P>>h)%4
        out.append([d,a,C,None if not H else v(H)-base,beta,residue])
    return sorted(out)


def run():
    area=OUT.parent
    full=dict(tuple(map(int,line.split()[:2])) for line in (area/'counts.txt').read_text().splitlines())
    losses=[list(map(int,row.split()[:4])) for row in (area/'losses.txt').read_text().splitlines()]
    tally=Counter();rows=[];export=sha256()
    for k in range(2,257):
        pred=candidates(k)
        reader=local.Census(k,2*k+32)
        def label(a,d):
            _,c,L=reader.degree(a,d)
            fac=parity_check.factors(a,d,c)
            body=parity_check.normalized(k,fac,c)
            index=max(i for i,t in enumerate(body) if t)+1-sum(s==0 for z,s in fac)
            check(L==index,('index',k,a,d))
            return index
        initial=[[label(a,d) for a in range(1<<d)] for d in range(5)]
        check(all(1+x==initial[d+1][a]+initial[d+1][a+(1<<d)]
                  for d in range(4) for a,x in enumerate(initial[d])),('early loss',k))
        cap=max(initial[4])
        paid=[]
        before=None
        if cap>2:
            mode='initial cap failed'
        else:
            for d,a,C,u,beta,v4 in pred:
                if before is not None and d>before:break
                indices=[label(a,d),label(a,d+1),label(a+(1<<d),d+1)]
                check(indices==[2,0,1 if v4 else 3],('wrong fork',k,a,d,indices))
                if v4:paid.append([k,a,d,2])
                else:before=d
            if before is None:
                mode='exact two-moment count'
                check(k-full[k]==2*len(paid),('total mismatch',k))
                check(sorted(paid)==sorted(r for r in losses if r[0]==k),('wrong location',k))
            else:
                mode='first transfer'
                check(sorted(r for r in losses if r[0]==k and r[2]<before)==
                      sorted(r for r in paid if r[2]<before),'earlier loss')
        tally[mode]+=1
        export.update((json.dumps([k,cap,pred,mode],separators=(',',':'))+'\n').encode())
        if pred:rows.append([k,cap,pred,mode])
    return dict(scope='k=2..256, start depth 4 and address cutoff 0. A first failure is reported, never extrapolated.',
                totals=dict(tally),columns=['k','max index at depth 4','candidates [d,a,C,vH,vV,P mod 4 after normalization]','status'],
                nonempty=rows,sha256={str(p.relative_to(HERE.parents[2])):sha256(p.read_bytes()).hexdigest()
                      for p in [HERE,Path(local.__file__),Path(parity_check.__file__),area/'counts.txt',area/'losses.txt']},
                trace=export.hexdigest())


if __name__=='__main__':
    data=run()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:f.write(json.dumps(data,indent=2)+'\n')
    elif sys.argv[1:]==[]:check(data==json.loads(OUT.read_bytes()),'changed result')
    else:check(sys.argv[1:]==['--probe'],'bad mode')
    print(data['totals'])
    for row in data['nonempty']:
        if row[0] in (14,27,29,59,78,187):print(row)
