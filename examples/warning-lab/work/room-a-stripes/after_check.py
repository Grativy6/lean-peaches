"""Immediate fate of a transferred pair. Compute the two rational
residues, compare with cleared polynomial degrees at both children,
then check the older complete table. No later loss is extrapolated.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json,sys
import parity_check
from run_family import factors,read

HERE=Path(__file__).resolve()
ROOT=HERE.parents[2]/'receipt-archives/2026-12-22-room-a-stripes'
OUTPUT=ROOT/'after-check.json'
FAMILY=ROOT/'run-family.json'
TABLE=ROOT/'frequency-verified/frequency.json'


def need(ok,why):
    if not ok:raise ArithmeticError(why)


def residue(k,a,d,C,i):
    # read(1+2i) = 2^d sum_j w_j/(a+2^d(1+2i)-j), including j=a.
    # After truncating at tri(d+2) every denominator costs at most d.
    # All terms with j>=C+4 therefore vanish at this precision.
    cut=min(C+3,(d+2)*(d+3)//2)
    z=a+((1+2*i)<<d)
    mod=C+4
    need(a<=cut<(1<<d),'cut')
    num=read(k,factors(z,cut,d,mod),mod)
    need(num%(1<<(C+2))==0,'unpaid transfer')
    return num>>(C+2)


def label(k,z,h,c):
    data=parity_check.factors(z,h,c)
    f=parity_check.normalized(k,data,c)
    return max(i for i,v in enumerate(f) if v)+1-sum(t==0 for _,t in data)


def fate(k,a,d,p):
    C=2*d-p-1
    need(a+a.bit_count()+(k-a).bit_count()-k.bit_count()==C,'constant')
    q=[residue(k,a,d,C,i) for i in (0,1)]
    even=[v%2==0 for v in q]
    if all(even):
        picture=[2,2]
        rise=[1,1]
    else:
        rise=[2 if v==0 else 1 if v==2 else 0 for v in q]
        picture=[3 if v==0 else 1 for v in q]
    A=a+(1<<d)
    need(label(k,A,d+1,C+3)==3,'wrong parent')
    children=[label(k,A+(i<<(d+1)),d+2,C+4+rise[i]) for i in (0,1)]
    need(picture==children,(k,a,d,p,q,children))
    return [k,q,picture,4-sum(picture)]


def paired(first,second):
    a,d,p=first['address'],first['depth'],first['p']
    x,y=first['transfer'],second['transfer']
    need(x+y==a-1+(1<<d),'pair')
    lanes=[];fail=[];frequencies=Counter()
    for i in range(4):
        kl=x+(i<<d)
        kr=y+(((-i)%4)<<d)
        need((kl+kr)%(1<<(d+2))==a-1+(1<<d),'child reflection')
        left,right=(fate(k,a,d,p) for k in (kl,kr))
        need(right[1]==[left[1][0],left[1][1]^2],'digit rule')
        need(left[2][0]==right[2][0],'left outcome')
        broken=left[3]!=right[3]
        need(broken==(left[2][1]==3 or right[2][1]==3),'mismatch')
        if broken:fail.append(i)
        for row in (left,right):frequencies[tuple(row[2])]+=1
        lanes.append([left,right])
    for side in (0,1):
        need(sum(row[side][3] for row in lanes)==4,'half')
        for child in (0,1):
            need(sorted(row[side][1][child] for row in lanes)==list(range(4)),'motion')
    need(len(fail) in (0,2),'failure count')
    if fail:
        need(fail[1]==fail[0]+2 and frequencies=={(1,1):4,(1,3):2,(3,1):2},'direction')
    else:need(frequencies=={(1,1):4,(2,2):4},'two simple children')
    return dict(address=a,depth=d,p=p,child=a+(1<<d),failures=fail,pairs=lanes)


def checks():
    old=json.loads(FAMILY.read_bytes())['data']
    records=[]
    direct=F();extended=F()
    for l,r in zip(old[::2],old[1::2]):
        d=l['depth']
        need((d,l['epsilon'])==(r['depth'],r['epsilon']),'branch')
        direct+=F(4 if l['epsilon'] else 6,1<<d)
        extended+=F(4 if l['epsilon'] else 7,1<<d)
        if not l['epsilon']:records.append(paired(l,r))
    need(extended==F(52342869971724201120037273883048921032837646075308907930492258865215248021639,
                       1<<259),'total')
    ref=json.loads(TABLE.read_bytes())
    covered=set()
    for rec in records:
        h=rec['depth']+1
        if h>ref['through']:continue
        a=rec['child']
        for x,w,y,i in ref['losses']:
            if (y,i)!=(a,h):continue
            need(0<=h+1-w<=1,'width')
            for j in range(1<<(h+1-w)):covered.add((x+(j<<w),y,i))
    predicted={(k,r['child'],r['depth']+1) for r in records if r['depth']<ref['through']
               for pair in r['pairs'] for k,reading,picture,loss in pair if loss}
    need(covered==predicted,'class comparison')
    census=[list(map(int,r.split()[:4])) for r in (ROOT/'losses.txt').read_text().splitlines()]
    extra=[]
    for k in range(2,2049):
        for z,a,h in predicted:
            if k%(1<<(h+1))==z:
                need([k,a,h,2] in census,'missing original loss')
                extra.append(k)
    need(len(extra)==len(set(extra))==17,'census')
    files=[HERE,HERE.with_name('run_family.py'),Path(parity_check.__file__),FAMILY,TABLE,ROOT/'losses.txt']
    return dict(scope='n=4..9. Transfer words only. One further split. The general rule has a separate Lean proof.',
                columns=['allowance','two right readings mod 4','child indices','lost here'],
                records=records,matched=len(predicted),extra=extra,
                direct=[direct.numerator,direct.denominator],extended=[extended.numerator,extended.denominator],
                sha256={str(f.relative_to(HERE.parents[2])):sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    out=checks()
    if sys.argv[1:]==['--record']:
        with OUTPUT.open('x') as f:f.write(json.dumps(out,indent=2)+'\n')
    elif sys.argv[1:]==[]:need(out==json.loads(OUTPUT.read_bytes()),'record changed')
    else:need(sys.argv[1:]==['--probe'],'arguments')
    print('Verified',len(out['records'])*8,'inputs,',out['matched'],'earlier extensions,',len(out['extra']),'more in census')
    for r in sorted(out['records'],key=lambda z:z['address']):print(r['address'],r['failures'])
    print(out['records'][0]['pairs'])
