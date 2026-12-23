"""Independent count controls for the two equal 83-bit words.
Read the proposed Lean covers. Interpolate on ordinary integers by
finite differences, then translate individual coefficients, without
the packed arithmetic. A whole class needs the separate Lean proof.
"""
from pathlib import Path
from hashlib import sha256
from math import comb, factorial
from collections import Counter
import json, re, sys
import local, parity_check

HERE=Path(__file__).resolve().parent
ARCH=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=ARCH/'seventeen-check.json'
K=9985152333594297462852007050927693361216
START=K%(1<<83)-17
LARGE=(0,1,5)
GROUPS=[HERE/f'LaneGroup{i}.lean' for i in range(0,44,4)]
POINTS=[HERE/f'LanePoint{j}.lean' for j in LARGE]


def need(ok,where):
    if not ok:
        raise ArithmeticError(where)


def v(n):
    need(n!=0,'zero order')
    return (n&-n).bit_length()-1


def walk(body):
    tokens=iter(re.findall(r'\.fork|\.leaf|\d+',body))
    seen=[]
    def read(a,d):
        name=next(tokens)
        if name=='.fork':
            read(a,d+1)
            read(a+(1<<d),d+1)
            return
        need(name=='.leaf','leaf')
        seen.append((a,d,*(int(next(tokens)) for _ in range(5))))
    read(0,0)
    need(next(tokens,None) is None,'extra data')
    return seen


def source():
    for file,i in zip(GROUPS,range(0,44,4),strict=True):
        body=file.read_text().split('List Cover := [')[1].split(']')[0]
        parts=body.split(',')
        need(len(parts)==4,'group length')
        for j,s in enumerate(parts):
            yield START+i+j,walk(s)
    for file,bit in zip(POINTS,LARGE,strict=True):
        body=file.read_text().split(': Cover :=')[1].split('theorem verified')[0]
        yield K+(bit<<136),walk(body)


def polys(k,rows):
    # P_c(i)=(-1)^c 2^i binom(k,i) i! (c-i)! at 0<=i<=c.
    # The extra bits guarantee exact division by the 2-part of j!.
    high=max(v0+H+1 for _,_,_,v0,_,H,_ in rows)
    top=max(c for _,_,c,*_ in rows)
    modulus=1<<high
    mask=modulus-1
    wide=(1<<(high+top))-1
    fac=[factorial(j) for j in range(top+1)]
    price=[v(n) for n in fac]
    inverse=[pow(f>>r,-1,modulus) for f,r in zip(fac,price)]
    index=[((comb(k,j)<<j)*fac[j])&wide for j in range(top+1)]
    out={}
    for c in sorted({row[2] for row in rows}):
        values=[((-1 if c%2 else 1)*index[j]*fac[c-j])&wide for j in range(c+1)]
        terms=[]
        for j in range(c+1):
            r=price[j]
            need(values[0]%(1<<r)==0,('difference',c,j))
            terms.append(((values[0]>>r)*inverse[j])&mask)
            values=[(y-x)&wide for x,y in zip(values,values[1:])]
        # Newton form to the ordinary power basis.
        coeff=[terms[-1]]
        for j in reversed(range(c)):
            coeff=[(terms[j]-j*coeff[0])&mask]+[(a-j*b)&mask for a,b in zip(coeff,coeff[1:])]+[coeff[-1]]
        out[c]=coeff
    return out


def translate(coeff,a,d,v0):
    # Truncated Horner evaluation at a+T. The requested coefficient i
    # gains d*i bits at a+2^d*T, so a longer vector cannot affect this layer.
    width=v0//d
    mask=(1<<(v0+1))-1
    r=[0]*(width+1)
    for x in reversed(coeff):
        for i in range(width,0,-1):
            r[i]=(a*r[i]+r[i-1])&mask
        r[0]=(a*r[0]+x)&mask
    return [(x<<(i*d))&mask for i,x in enumerate(r)]


def value(coeff,x,m):
    b=0
    for j in reversed(coeff):
        b=(x*b+j)%m
    return b


def leaf(k,row,coeff):
    a,d,c,v0,code,H,x=row
    need(0<d<=v0 and d<=H and k<1<<H and c<=k and 0<=a<1<<d and c<a+(1<<d),('room',row))
    target=translate(coeff,a,d,v0)
    bits=1<<v0
    need(all(t in (0,bits) for t in target),'common order')
    active=[j for j,n in enumerate(target) if n]
    need(active==[[0],[1],[0,1]][code],('layer',row))
    cost=sum(d if a==j else min(v(a-j),d) for j in range(c+1))
    need(v0+H+int(bool(code))*(H-d)<=cost+c,('tail',row))
    if code:
        need(x<1<<H and x%(1<<d)==a and not c<x<=k,('crossing',row))
        need(value(coeff,x,1<<(v0+H-d))==0,('address',row))
    return 1+(k-a)//(1<<d)-int(a<=c)+int(bool(code))


def triple(k,a,d):
    reader=local.Census(k,640)
    symbols=[]
    for x,q in [(a,d),(a,d+1),(a+2**d,d+1)]:
        _,mu,label=reader.degree(x,q)
        table=parity_check.factors(x,q,mu)
        out=parity_check.normalized(k,table,mu)
        check=max(i for i,t in enumerate(out) if t)+1-sum(h==0 for _,h in table)
        need(label==check,('independent product',a,q))
        symbols.append(label)
    return symbols


def earlier(s):
    # Check the two transfers and their later exclusion test.
    need(s%32768==28719 and s%2**83==START,'low bits')
    need((s+31)%2**74!=7699581298329487665230,'later class at 138')
    result=[]
    for j in (12,31):
        a=138
        path=[]
        for d in range(8,14):
            p,l,r=triple(s+j,a,d)
            need(p==3 and (l,r) in ((2,2),(3,1),(1,3)),('tip',j,d))
            path.append([a,d,l,r])
            if l==r:
                break
            if r>l:
                a+=1<<d
        need(path[-1][2:]==[2,2],'division')
        result.append(path)
    return result


def run():
    routes=earlier(START)
    ledger=[]; examples=[]
    for digit in range(8):
        k=K+(digit<<136)
        for lift in [0,1,257]:
            x=k+(lift<<139)
            need(earlier(x-17)==routes,'path drift')
            p=triple(x,258,138)
            child=triple(x,258+(1<<138),139)
            need(p==([2,0,3] if digit%4==1 else [2,0,1]),'primary')
            if digit%4==1:
                need(child==([3,2,2] if digit==5 else [3,1,1]),'child')
            if not lift:
                examples.append([digit,str(x-17),str(x),p,child if digit%4==1 else None])
    parity_check.binomial.cache_clear()
    digest=sha256()
    lengths=Counter()
    control=None
    for k,rows in source():
        coeff=polys(k,rows)
        high=max(d for a,d,*_ in rows)
        need(sum(1<<(high-d) for a,d,*_ in rows)==1<<high,'partition')
        lower=sum(leaf(k,row,coeff[row[2]]) for row in rows)
        h=2 if k in (K,K+(1<<136)) else 0
        need(lower==k-h,('lower bound',k,lower))
        early=sum(a<=c for a,d,c,*_ in rows)
        reserved=sum(bool(r[4]) for r in rows)
        need(k+1-early+reserved==lower,'tags')
        ledger.append([str(k),str(lower),len(rows),early,reserved,high,max(r[2] for r in rows)])
        lengths.update([r[4] for r in rows])
        for row in rows:
            digest.update((str(k)+' '+' '.join(map(str,row))+'\n').encode())
        if control is None:
            for row in rows:
                a,d,c,v0,code,H,x=row
                y=a if a>c else a+2**d
                if code and y<=k:
                    try:
                        leaf(k,(a,d,c,v0,code,H,y),coeff[c])
                    except ArithmeticError as failure:
                        need(failure.args[0][0]=='crossing','wrong failure')
                        control=[str(k),a,d,str(x),y]
                        break
                    raise ArithmeticError('collision passed')
    need([int(v[0]) for v in ledger]==list(range(START,START+44))+[K+(j<<136) for j in LARGE],'range')
    need(control is not None,'negative control')
    files=GROUPS+POINTS+[Path(__file__),HERE/'seventeen.py',Path(local.__file__),
                           Path(parity_check.__file__),Path(parity_check.parity.__file__)]
    return dict(scope='Independent lower bounds and sampled branch checks. Extension claims use Lean.',
        twin=str(START),principal=str(K),paths=routes,extensions=examples,
        columns=['allowance','lowerBound','regions','charged','reserved','maxDepth','maxCut'],
        ledger=ledger,regions=sum(lengths.values()),codes=dict(sorted((str(k),v) for k,v in lengths.items())),
        collision=control,transcript=digest.hexdigest(),
        sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    result=run()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(result,indent=2)+'\n')
    elif not sys.argv[1:]:
        need(json.loads(OUT.read_bytes())==result,'changed')
    else:
        need(sys.argv[1:]==['--probe'],'usage')
    print(len(result['ledger']),'allowances,',result['regions'],'regions,',result['transcript'])
    print(result['ledger'][-3:])
