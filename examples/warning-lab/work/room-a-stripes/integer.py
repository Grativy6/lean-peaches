"""Second certificate route. No geometric series, fractions, or modular inverses.
Compute the full low-degree integer pencil from primitive linear factors.
"""
from math import comb
from pathlib import Path
import json, sys

WITNESS=1082027908414798
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'receipt-archives/2026-12-22-room-a-stripes'
BASE=ROOT/'work/claim-window-roots'


def check(ok,message):
    if not ok:
        raise ArithmeticError(message)


def cost(a,j,d):
    z=a-j
    if z==0:return d
    h=0
    while h<d and z%2==0:
        h+=1
        z//=2
    return h


def mul(p,x,y):
    old=[0]+p
    return [x*b+y*a for a,b in zip(old,p+[0])]


def local(k,a,d,mu):
    check(k>=mu and 0<=a<2**d,'template range')
    product=[1]
    total=[]
    choose=1
    gain=[]
    inside=0
    # All entries below are ordinary signed integers, before any modulus.
    for j in range(mu+1):
        w=(-2)**j*choose
        h=cost(a,j,d)
        if h==d:inside+=1
        gap=d-h
        x,y=(a-j)//(1<<h),1<<gap
        total=[u+w*y*v for u,v in zip(mul(total,x,y),product,strict=True)]
        product=mul(product,x,y)
        if j>0:gain.append(j-(j.bit_length()-1)+gap)
        numerator=choose*(k-j)
        check(numerator%(j+1)==0,'nonintegral binomial')
        choose=numerator//(j+1)
    check(any(v%2 for v in product),'nonprimitive product')
    check(all(v%(1<<mu)==0 for v in total),'content too small')
    odd=[i for i,v in enumerate(total) if (v>>mu)%2]
    check(bool(odd),'content too large')
    n=1+(k-a)//(1<<d)
    # Each internal factor for j>mu contributes exactly one degree.
    degree=odd[-1]+n-inside
    e=max(0,mu+1-min(gain))
    return dict(a=a,d=d,cut=mu,odd=odd,insideLow=inside,inside=n,degree=degree,
                bits=e,L=1+odd[-1]-inside)


def audit():
    first=json.loads((OUT/'certificates.json').read_bytes())['rows']
    results=[]
    for row in first:
        k=row['k']
        a=row['center']
        d=row['depth']
        cells=row['cells']
        second=[]
        for label,(b,l) in zip(cells,[(a,d),(a,d+1),(a+2**d,d+1)],strict=True):
            disk=local(k,b,l,label['mu'])
            for key in ['inside','degree','bits','L']:
                check(disk[key]==label[key],(k,b,l,key,disk[key],label[key]))
            second.append(disk)
        p,q,r=second
        loss=p['degree']-q['degree']-r['degree']
        check(loss==2,(k,a,d))
        check(max(t['bits'] for t in second)==row['periodBits'],'changing residue class')
        print('split',k,a,d,'odd powers',[f['odd'] for f in second],'drop',loss,flush=True)
        results.append(dict(k=k,disks=second,loss=loss))
    check([(t['k'],t['disks'][0]['a']) for t in results[-2:]]==[(WITNESS,138),(WITNESS,99)],
          'distinct splits')
    return results


def direct(stop):
    # Deliberately use the original falling-factorial recurrence instead
    # of the interpolation formula. Translate and scale exactly on each node.
    from local import Census
    wanted={int(k):int(r) for k,r,*_ in map(str.split,(BASE/'census.txt').read_text().splitlines())}
    falling=[1]
    F=[1]
    visits=0
    for k in range(1,stop+1):
        falling=mul(falling,1-k,1)
        F=[k*c+b for c,b in zip(F+[0],falling,strict=True)]
        census=Census(k)
        def walk(a,d,f):
            nonlocal visits
            visits+=1
            minimum=min((c&-c).bit_length()-1 for c in f if c)
            reduced=[c>>minimum for c in f]
            D=max(j for j,c in enumerate(reduced) if c%2)
            check(D==census.degree(a,d)[0],('local degree',k,a,d))
            if D<=1:return D
            l=[v<<i for i,v in enumerate(reduced)]
            b=reduced[:]
            for t in range(k):
                for i in range(k-1,t-1,-1):
                    b[i]+=b[i+1]
            r=[v<<i for i,v in enumerate(b)]
            return walk(a,d+1,l)+walk(a+(1<<d),d+1,r)
        n=walk(0,0,F)
        check(n==wanted.get(k,1),('direct count',k))
    print('Direct falling-product test through',stop,':',visits,'nodes, no discrepancies.')
    return visits


if __name__=='__main__':
    data=dict(splits=audit(),directThrough=128,nodes=direct(128))
    file=OUT/'integer.json'
    if sys.argv[1:]==['--record']:
        with file.open('x') as f:f.write(json.dumps(data,indent=2)+'\n')
    elif file.exists():
        check(json.loads(file.read_bytes())==data,'different receipt')
