"""Predict the ending classes at addresses 2^n - 2^p + 2.
Compare with cleared integer products and with the earlier census.
All arithmetic is integral. Failure to certify a class aborts the run.
"""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
import json,sys
import parity_check as product
from run_rows import propose,v

HERE=Path(__file__).resolve()
ROOT=HERE.parents[2]/'receipt-archives/2026-12-22-room-a-stripes'
TABLE=ROOT/'frequency-verified/frequency.json'
OUT=ROOT/'run-family.json'


def need(ok,msg):
    if not ok:raise ArithmeticError(msg)


def factors(a,cut,shift,bits):
    """Multipliers for the signed binomials, with a power of two cleared."""
    modulus=1<<bits
    result=[]
    for j in range(cut+1):
        if j==a:result.append(0);continue
        t=v(a-j)
        need(t<=shift,'denominator')
        coeff=(1<<(shift-t))*pow((a-j)>>t,-1,modulus)
        result.append(coeff%modulus)
    return result


def read(k,coeff,bits):
    """Directly form each binomial from its predecessor. Terms j>=bits
    after clearing cannot contribute since every multiplier is integral."""
    z=0
    c=1
    mask=(1<<bits)-1
    for j in range(min(k+1,bits,len(coeff))):
        if j:c=c*(k+1-j)//j
        r=(((c&mask)<<j)&mask)*coeff[j]
        z=z-r if j%2 else z+r
    return z&mask


def direct(a,d,k,mu,C):
    # Compare the second digit at the actual right address with a
    # completely separate reconstruction from integer polynomial factors.
    # In the right sum j>mu+1 costs at least j+1, since j <= tri(d+1) < 2^d.
    cut=min(mu+1,(d+1)*(d+2)//2)
    P=factors(a+(1<<d),cut,d,mu+2)
    rhs=read(k,P,mu+2)
    need(rhs%(1<<mu)==0,(a,k,'order'))
    scores=[]
    for x,t,price in [(a,d,mu),(a,d+1,C),(a+(1<<d),d+1,mu+1)]:
        if x!=a:price=mu+1+min(2,(v(rhs)-mu) if rhs else 2)
        fac=product.factors(x,t,price)
        f=product.normalized(k,fac,price)
        scores.append(max(j for j,z in enumerate(f) if z)+1-sum(s==0 for _,s in fac))
    need(scores==[2,0,1 if rhs else 3],(a,d,k,scores,rhs))
    return rhs>>mu


def classify(n,p,b):
    a=(1<<n)-(1<<p)+2
    x,base,_,_,_=propose(n,p,b)
    lam=a.bit_count()+(x-a).bit_count()-x.bit_count()
    C=a+lam
    d,eps=divmod(C+p+1,2)
    target=C-d
    e=target+p-1
    need(e==d+eps-2 and base<=e and a<=x<1<<base and d>n,(a,d,x,e))
    # Through e bits the largest requested order is target. For j<a
    # omit j>=target+n, since v(a-j)<=n-1. Above a use j-v(j-a)>=j/2.
    cut=max(target+n,2*target)
    shift=max(cut,a).bit_length()-1
    coeff=factors(a,cut,shift,target+shift+1)
    for i in range(base,e):
        bits=i+1-p+shift
        z=read(x,coeff,bits+1)
        need(z in (0,1<<bits),(x,i,z))
        if z:x+=1<<i
    need(read(x,coeff,target+shift)==0,"lift did not settle")
    mu=2*d-p-1
    vals=[direct(a,d,x+(j<<e),mu,C) for j in range(4)]
    if eps:need(all(z&1 for z in vals),('odd case',a,vals))
    else:need(sorted(vals)==[0,1,2,3],('four digits',a,vals))
    bad=next((x+(j<<e) for j,z in enumerate(vals) if not z),None)
    return dict(n=n,p=p,address=a,parity=b,depth=d,epsilon=eps,width=e,base=x,
                transfer=bad,readings=vals,lambda_order=lam)


def crop(rows):
    """Expand each reference word to the two extra bits in the new test."""
    table=json.loads(TABLE.read_bytes())
    need(table['through']==71,'scope')
    selected={row['address'] for row in rows}
    # The next address length has n=10, so a>=514 and d>71.
    need((1<<9)+2>2*(table['through']+1),'range')
    covered=set()
    for x,e,a,d in table['losses']:
        if a not in selected:continue
        matches=[z for z in rows if z['address']==a and z['parity']==x%2 and z['depth']==d]
        need(len(matches)==1,(x,e,a,d))
        z=matches[0]
        need(z['width']<=e<=z['width']+2,'unexpected precision')
        for u in range(1<<(z['width']+2-e)):
            key=(x+(u<<e),a,d)
            need(key not in covered,'overlap')
            covered.add(key)
    expected={(z['base']+(i<<z['width']),z['address'],z['depth'])
              for z in rows if z['depth']<=71 for i,digit in enumerate(z['readings']) if digit}
    need(covered==expected,(sorted(covered-expected)[:4],sorted(expected-covered)[:4]))
    return len(covered)


def small(rows):
    known=[list(map(int,row.split()[:4])) for row in (ROOT/'losses.txt').read_text().splitlines()]
    inside={z['address'] for z in rows}
    need(all(a in inside or not any(a==(1<<a.bit_length())-(1<<p)+2
         for p in range(3,a.bit_length())) for _,a,_,_ in known),'missed address')
    predicted=[]
    for k in range(2,2049):
        for z in rows:
            if k%(1<<z['width'])!=z['base']:continue
            if z['transfer']!=k%(1<<(z['width']+2)):
                predicted.append([k,z['address'],z['depth'],2])
    need(sorted(predicted)==sorted(row for row in known if row[1] in inside),'old census')
    return dict(count=len(known),matched=len(predicted),outside=len(known)-len(predicted),
                counts=sorted(Counter(x[1] for x in known).items()))


def audit():
    rows=[];mirrors=[]
    for n in range(4,10):
        for p in range(3,n):
            l,r=(classify(n,p,b) for b in (0,1))
            rows.extend([l,r])
            paired=(l['width']==r['width'] and l['depth']==r['depth'] and
              (l['base']+r['base']+1-l['address'])%(1<<l['width'])==0 and
              (l['epsilon']==r['epsilon']==1 or l['epsilon']==r['epsilon']==0 and
               (l['transfer']+r['transfer']+1-l['address'])%(1<<(l['width']+2))==0))
            if paired:mirrors.append(l['address'])
    inputs=[HERE,HERE.with_name('run_rows.py'),Path(product.__file__),TABLE,ROOT/'losses.txt']
    return dict(scope='4<=n<=9, 3<=p<n. Local losses only. No new global count.',
                data=rows,mirrors=mirrors,matched_extensions=crop(rows),census=small(rows),
                sha256={str(f.relative_to(HERE.parents[2])):sha256(f.read_bytes()).hexdigest() for f in inputs})


if __name__=='__main__':
    data=audit()
    raw=json.dumps(data,indent=2)+'\n'
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:f.write(raw)
    elif sys.argv[1:]:
        need(sys.argv[1:]==['--probe'],'arguments')
    else:
        need(OUT.read_text()==raw,'record changed')
    print(len(data['data']),'classes,',len(data['mirrors']),'reflections,',data['matched_extensions'],'earlier extensions')
    print(data['census'])
    for z in data['data'][:12]:print(z['address'],z['parity'],z['depth'],z['width'],z['base'],z['transfer'],z['readings'])
