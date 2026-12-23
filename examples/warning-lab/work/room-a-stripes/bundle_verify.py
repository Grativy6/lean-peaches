"""Independent check of the packed census and all six first full blocks.

Read the Lean proposals. Rebuild each whole polynomial by synthetic
division. The enumeration and both coefficient encodings are untrusted.
"""
from pathlib import Path
from math import comb
from hashlib import sha256
from functools import lru_cache
from collections import Counter
import re, json, sys

HERE=Path(__file__).resolve().parent
ARCH=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=ARCH/'bundle-check.json'
BASES=(6063,12207,12335,34863,178095,223279)
PACKED=[HERE/f'BundleRows{i}.lean' for i in range(9)]
PLAIN=[HERE/f'BlockAt{i}.lean' for i in BASES[1:]]


def require(test,what):
    if not test:
        raise ArithmeticError(what)


def decode(z):
    def next_node(d):
        nonlocal z
        require(d<=16 and z>0,'truncated or deep')
        if z&1:
            body=(z&((1<<44)-1))>>1
            z>>=44
            return body%64,(body>>6)%64,(body>>12)%4,(body>>14)%32,body>>19
        z>>=1
        return next_node(d+1),next_node(d+1)
    tree=next_node(0)
    require(z==0,'trailing bytes')
    return tree


def explicit(line):
    stream=iter(re.findall(r'\.fork|\.leaf|\d+',line))
    def part():
        symbol=next(stream)
        if symbol=='.fork':
            return part(),part()
        require(symbol=='.leaf','constructor')
        return tuple(int(next(stream)) for _ in range(5))
    value=part()
    require(next(stream,None) is None,'trailing data')
    return value


def read():
    rows={}
    for file in PACKED:
        for a,body in re.findall(r'def data(\d+) : List ℕ := \[(.*?)\]',file.read_text(),re.S):
            for i,num in enumerate(re.findall('0x[0-9a-f]+',body),int(a)):
                require(i not in rows,('duplicate',i))
                rows[i]=decode(int(num,16))
    for file,k in zip(PLAIN,BASES[1:],strict=True):
        body=file.read_text().split('List Cover := [')[1].split(']')[0].strip()
        for i,line in enumerate(body.splitlines(),k):
            require(i not in rows,('duplicate',i))
            rows[i]=explicit(line)
    require(set(rows)==set(range(2049))|{b+i for b in BASES for i in range(44)},'coverage')
    return rows


@lru_cache(None)
def omit(c):
    base=[1]
    for j in range(c+1):
        base=[u-j*v for u,v in zip([0]+base,base+[0],strict=True)]
    products=[]
    for i in range(c+1):
        q=[0]*(c+1)
        q[c]=base[c+1]
        for j in reversed(range(c)):
            q[j]=base[j+1]+i*q[j+1]
        require(base[0]+i*q[0]==0,('division',c,i))
        products.append(q)
    return base,products


@lru_cache(96)
def polynomial(k,c):
    base,terms=omit(c)
    w=[(-2)**i*comb(k,i) for i in range(c+1)]
    p=[sum(a*b for a,b in zip(w,col,strict=True)) for col in zip(*terms,strict=True)]
    return base,p


def at(p,x):
    y=0
    for z in reversed(p):
        y=y*x+z
    return y


def shift(p,a,d):
    return [sum(p[i]*comb(i,j)*a**(i-j) for i in range(j,len(p))) << (d*j) for j in range(len(p))]


def order(n):
    require(n!=0,'order zero')
    return (n&-n).bit_length()-1


def layer(p):
    v=min(order(n) for n in p if n)
    return v,tuple(i for i,n in enumerate(p) if (n>>v)&1)


def leaf(k,a,d,row,stats):
    c,v,code,H,x=row
    require(0<=a<1<<d and c<=k and c<a+(1<<d) and code in (0,1,2),'scope')
    tags=1+(k-a)//(1<<d)
    early=int(a<=c)
    stats['leaves']+=1
    if c==k and code==0:
        require(tags==early,'unclaimed')
        stats['unclaimed']+=1
        return 0
    base,p=polynomial(k,c)
    coefficients=shift(p,a,d)
    require(layer(coefficients)==(v,((0,),(1,),(0,1))[code]),('layer',k,a,d,row))
    if c==k:
        require(tags==early and code!=0,'end')
        stats['directLinear']+=1
        return 1
    stats['packed']+=1
    require(d<=H and k<2**H and d>0 and d<=v,'depth')
    if code:
        require(x<2**H and x%2**d==a and not (c<x<=k),'collision')
        require(at(p,x)%2**(v+H-d)==0,'occupancy')
    t=layer(shift(base,a,d))[0]
    require(v+H+int(bool(code))*(H-d)<=t+c,'later factors')
    # Audit the two bounds used in the fast evaluation against actual coefficients.
    q=c*(k.bit_length()-1+d+6)+v+6
    B=1<<q
    R=(c+1)*(2*(k+1)*(a+c+2**d+1))**c
    require(2*R+2**(v+1)<B and max(map(abs,coefficients))<=R,'overlap')
    z=a+(1<<d)*B
    require(order(at(base,z))==t+q*early,'product order')
    value=at(p,z)-(int(code!=1)+B*int(code!=0))*2**v
    for j in range(v//d+1):
        digit=(value+B//2)%B-B//2
        actual=coefficients[j] if j<len(coefficients) else 0
        wanted=2**v*int((j==0 and code!=1) or (j==1 and code!=0))
        require(digit==actual-wanted and digit%2**(v+1)==0,'signed digit')
        stats['negativeDigits']+=int(digit<0)
        value=(value-digit)//B
        stats['digits']+=1
    return tags-early+int(bool(code))


def total(k,tree,stats):
    def visit(a,d,item):
        if len(item)==5:
            return leaf(k,a,d,item,stats)
        return visit(a,d+1,item[0])+visit(a+(1<<d),d+1,item[1])
    return visit(0,0,tree)


def proposals():
    def rows(file):
        return [list(map(int,re.findall(r'[0-9]+',s))) for s in file.read_text().splitlines()
                if re.match(r'^\s*⟨\d+,',s)]
    return rows(HERE/'StripeTable.lean')+rows(HERE/'BlockRows.lean')


def blocker(classes,start,bits):
    for off in (12,31):
        for num,e,a,d,*_ in classes:
            if e<=bits and (start+off)%2**e==num:
                return [off,a,d,e]
    return None


def run():
    trees=read()
    counts={}; stats=Counter()
    totals=sha256()
    for k,t in sorted(trees.items()):
        counts[k]=total(k,t,stats)
        totals.update(f'{k} {counts[k]}\n'.encode())
    previous={int(s[0]):int(s[1]) for s in (line.split() for line in (ARCH/'counts.txt').read_text().splitlines())}
    require(set(previous)==set(range(2,2049)) and all(counts[k]==v for k,v in previous.items()),'full census')
    require(all(counts[b+i]==b+i for b in BASES for i in range(44)),'44 runs')
    lost=[k for k in previous if counts[k]<k]
    require(len(lost)==127 and all(k-counts[k]==2 for k in lost),'missing')
    classes=proposals()
    require(len(classes)==37 and all(len(c)==8 for c in classes),'proposal list')
    for k,e,a,d,n,h,i,j in classes:
        base,p=polynomial(k,n)
        for b,t,v,rank in [(a,d,h,2),(a,d+1,i,0),(a+2**d,d+1,j,0)]:
            g=layer(shift(base,b,t))[0]
            r,survive=layer(shift(p,b,t))
            require(r==v and max(survive)==rank and v+t<=g+n,'blocker polynomial')
            for l in range(1,n+1):
                f=t if b==l else min(t,order(b-l))
                require(f+max(v+1-g,0)<=e+l-(l.bit_length()-1),'blocker extension')
    roots={b%16384:b for b in BASES}
    exceptions=[];stops=[]
    for r in range(16384):
        if any((r+i)%128 in (14,27,46,91,110,123) for i in range(44)):
            continue
        if not blocker(classes,r,14):
            exceptions.append(r)
    require(exceptions==sorted(roots),'14-bit starts')
    for r,first in sorted(roots.items()):
        for k in range(r,first,16384):
            h=blocker(classes,k,19)
            require(h is not None,('earlier',k))
            stops.append([k,*h])
    tests=[]
    def reject(label,f):
        try:
            f()
        except ArithmeticError:
            tests.append(label)
        else:
            raise AssertionError(label)
    # Reject corrupt trees and a proposed residue occupied by a later tag.
    reject('extra word after the tree',lambda:decode(1+(1<<44)))
    reject('missing branch',lambda:decode(2))
    leaf(64,4,3,(9,7,1,7,4),Counter())
    reject('reserved tag collision',lambda:leaf(64,4,3,(9,7,1,7,12),Counter()))
    leaf(13,15,4,(7,10,2,4,15),Counter())
    reject('wrong linear constant at H=d',lambda:leaf(13,15,4,(7,10,1,4,15),Counter()))
    # The polynomial B-X vanishes at B without a zero slope. A size check matters.
    B=64
    require(at([B,-1],B)==0 and (-1)%4!=0,'packed cancellation')
    reject('signed overlap',lambda:require(2*max(B,1)<B,'overlap'))
    files=PACKED+PLAIN+[HERE/f for f in ('BundleCheck.lean','BlockRows.lean','StripeTable.lean','bundle_census.py',
        'full_blocks.py','local.py','compress.py')]+[Path(__file__),ARCH/'counts.txt',ARCH/'losses.txt']
    raw=[list(map(int,line.split()[:4])) for line in (ARCH/'losses.txt').read_text().splitlines()]
    require(sorted(k for k,a,d,l in raw if l==2)==lost and len(raw)==len(lost),'routes')
    return dict(scope='Independent finite arithmetic. Exact counts use the two proof directions.',
        rows=len(trees),stats=dict(stats),totals=totals.hexdigest(),census=len(previous),
        full=len(previous)-len(lost),missingPair=len(lost),
        extra=[k for k in lost if k%32 not in (14,27)],retained=[k for k in previous if k%32 in (14,27) and k not in lost],
        first=[[r,b] for r,b in sorted(roots.items())],earlier=stops,controls=tests,
        sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    result=run()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(result,indent=2)+'\n')
    elif not sys.argv[1:]:
        require(json.loads(OUT.read_bytes())==result,'changed')
    else:
        require(sys.argv[1:]==['--probe'],'usage')
    print(result['rows'],result['stats'],result['totals'])
    print(result['first'],len(result['earlier']),'earlier exclusions.')
