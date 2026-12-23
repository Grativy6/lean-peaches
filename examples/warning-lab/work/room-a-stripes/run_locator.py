"""One address per allowance, exact integer replay. No census lookup
in locate() or test(). Run with --one K to print a single calculation.
A transfer reports the immediate outcome only.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from fractions import Fraction
from math import comb
import json,sys

HERE=Path(__file__).resolve()
ROOT=HERE.parents[2]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=ROOT/'locator.json'


def need(ok,item):
    if not ok:raise ArithmeticError(item)


def v(x):
    if not x:raise ArithmeticError('order of zero')
    return (x&-x).bit_length()-1


def positive_price(p,k):
    m=(1<<p)-3
    i=k%2
    choose=1 if i==0 else m
    num,den=0,1
    while i<=m:
        x=k+i+1
        need(x%2==1,'denominator')
        num,den=num*x+choose*den,den*x
        choose=choose*(m-i)*(m-i-1)//((i+1)*(i+2))
        i+=2
    return v(num)-m


def direct_price(p,k):
    num,den,w=0,1,1
    for i in range(k+1):
        x=2-(1<<p)-i
        num,den=num*x+w*den,den*x
        w=-2*w*(k-i)//(i+1)
    return v(num)-v(den)


def locate(k):
    need(k>=2,'k must be at least two')
    p=v(k-k%2)+2
    if p==3:
        quadratic=2*k*k+(17*k+31 if k%2 else 11*k+10)
        order=v(quadratic)-2
    elif k<(1<<(p-1)):
        order=direct_price(p,k)
    else:
        order=positive_price(p,k)
    n=p+1+order
    need(n>p,'address too short')
    return p,n,(1<<n)-(1<<p)+2


def first_zero(a,k,t):
    # j<a costs at least j-floor(log2 a), j>a costs at least j/2.
    # The precision grows only while every previous test was zero.
    r=a.bit_length()-1
    request=0
    while request<t:
        request=min(t,max(4,request*2))
        cut=min(k,max(request+r,2*request))
        clear=max(cut,a).bit_length()-1
        mod=1<<(request+clear)
        val,w=0,1
        for j in range(cut+1):
            if j!=a:
                z=a-j
                u=v(z)
                val+=(w<<(clear-u))*pow(z>>u,-1,mod)
                val%=mod
            w=-2*w*(k-j)//(j+1)
        if val:return False
    return True


def right(a,k,d,p):
    # Normalize the actual interpolation polynomial at 1. For
    # j>mu+1 the omitted scaled summand costs at least j+1.
    mu=2*d-p-1
    cut=min(k,mu+1,(d+1)*(d+2)//2)
    need(a<=cut<(1<<d),'shortening failed')
    z=a+(1<<d)
    w,B,P=1,1,0
    for i in range(cut+1):
        B,P=B*(z-i),P*(z-i)+w*B
        w=-2*w*(k-i)//(i+1)
    price=v(B)-d+mu
    need(price>=0 and P%(1<<price)==0,'right price')
    return (P>>price)%4


def test(k):
    p,n,a=locate(k)
    if a>k:return [p,n,a,'above input']
    C=a+a.bit_count()+(k-a).bit_count()-k.bit_count()
    d=(C+p+1)//2
    t=C-d
    need(d>n and t>=0,'threshold')
    if not first_zero(a,k,t):return [p,n,a,'first sum',d,t]
    price=right(a,k,d,p)
    return [p,n,a,'loss' if price else 'transfer',d,t,price]


def audit():
    visits=[];stats=Counter();labels=Counter()
    raw=sha256()
    for k in range(2,2050):
        row=test(k)
        p,n,a,state=row[:4]
        need(n==p+1+positive_price(p,k),('positive',k))
        if k<=512:need(n==p+1+direct_price(p,k),('negative',k))
        if a<=k:
            need(row[4]==(a+v(comb(k,a))+p+1)//2,'depth')
        stats[state]+=1
        labels[a]+=1
        visits.append([k,*row])
        raw.update((json.dumps([k,*row],separators=(',',':'))+'\n').encode())
    # The length n projection uses n-1 low digits, giving two
    # classes per 2^(n-1) inputs on each complete period.
    for n in range(4,13):
        for p in range(3,n):
            a=(1<<n)-(1<<p)+2
            need(labels[a]==2*(2048>>(n-1)),('share',n,p))
    # Compare after the predictions, including all tested extensions
    # from the earlier general family table.
    known=[list(map(int,s.split()[:4])) for s in (ROOT/'losses.txt').read_text().splitlines()]
    selected=[[k,a,d,2] for k,p,n,a,state,d,*_ in (r for r in visits if r[4]=='loss') if k<=2048]
    need(selected==[r for r in known if r[1] in (10,18)],'direct losses')
    paths=json.loads((ROOT/'run-paths.json').read_text())['records']
    moved=[[r[0],r[3]] for r in visits if r[4]=='transfer' and r[0]<=2048]
    need(moved==[r[:2] for r in paths],'transfer list')
    probes=0
    family=json.loads((ROOT/'run-family.json').read_text())['data']
    for row in family:
        for i,code in enumerate(row['readings']):
            k=row['base']+(i<<row['width'])
            res=test(k)
            need(res[:5]==[row['p'],row['n'],row['address'],'loss' if code else 'transfer',row['depth']],
                 ('extension',row,k,res))
            # Multiplication by the odd factor removed in the Run
            # expression does not change whether the value is zero.
            need((res[-1]==0)==(code==0),('decision',k))
            probes+=1
    subtotal=sum((Fraction(3 if z['epsilon']==0 else 2,1<<z['depth']) for z in family),Fraction())
    need(subtotal==Fraction(22432784762672141807586079988935099189554745654021186201371582092422078797891,
                           1<<258),'dyadic total')
    files=[HERE,ROOT/'losses.txt',ROOT/'run-paths.json',ROOT/'run-family.json']
    return dict(scope='Full 2048-input period from 2 through 2049. Direct losses in this family only.',
        states=dict(stats),candidate_counts=[list(x) for x in sorted(labels.items())],trace=raw.hexdigest(),
        negative_crosscheck=[2,512],positive_crosscheck=[2,2049],extension_checks=probes,
        split_count=len(selected),transfer_count=len(moved),
        subtotal=[subtotal.numerator,subtotal.denominator],
        examples=[visits[k-2] for k in (2,6,10,14,27,29,46,59,78,187,590,2036,2048,2049)],
        sha256={str(f.relative_to(HERE.parents[2])):sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    if sys.argv[1:2]==['--one'] and len(sys.argv)==3:
        print('p, n, address, outcome, optional depth, threshold and right digit')
        print(test(int(sys.argv[2])))
    else:
        data=audit()
        if sys.argv[1:]==['--record']:
            with OUT.open('x') as f:f.write(json.dumps(data,indent=2)+'\n')
        elif sys.argv[1:]==[]:need(data==json.loads(OUT.read_bytes()),'changed input or output')
        else:need(sys.argv[1:]==['--probe'],'bad option')
        print(data['states'],data['extension_checks'])
        for row in data['examples']:print(*row)
