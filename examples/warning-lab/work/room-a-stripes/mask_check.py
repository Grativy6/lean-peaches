"""Finite audit for the fixed-position screen. Count digit patterns by
inclusion-exclusion and by a suffix-length automaton. The decisions are
also compared directly on every reading through p=6. Only --record writes.
"""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import json,sys

HERE=Path(__file__).resolve().parent
R=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=R/'mask-check.json'


def need(ok,why):
    if not ok:
        raise ArithmeticError(why)


def length(p):
    return 13 if p==4 else 2*p+6


def first(h):
    return 128<=h<133 or 256<=h<266 or 384<=h<398


def inclusion(p):
    # Positions 2..H occupy the upper H-1 bits of the word, parity the last.
    H=length(p)
    front=[v for v in range(512) if first(v)]
    result=0
    for selection in range(1 << (p-3)):
        zeros=0
        for s in range(4,p+1):
            if (selection >> (s-4))&1:
                size=9 if s==4 else s+6
                zeros |= ((1 << size)-1) << (H-s-size+1)
        head=zeros >> (H-9)
        compatible=sum(1 for n in front if not head&n)
        # With an offending ten-bit prefix, only the odd endings leave.
        forbidden=compatible << (H-10-zeros.bit_count()+head.bit_count())
        result+=(-1)**selection.bit_count()*((1 << (H-zeros.bit_count()))-forbidden)
    return result


def automaton(p):
    # The key is the length of the trailing run of zeros.
    # Each word has one or two permitted parity choices at position m.
    prev=Counter()
    for n in range(512):
        zeros=len(f'{n:010b}')-len(f'{n:010b}'.rstrip('0'))
        w=n//128
        live=w>0 and (n%128)*247<9*128*w
        prev[zeros]+=1 if live else 2
    for j in range(11,length(p)+1):
        step=Counter()
        for run,count in prev.items():
            step[0]+=count
            d=run+1
            if j==13 and d>=9:
                continue
            if j>=16 and j%2==0 and d>=j//2+3:
                continue
            step[d]+=count
        prev=step
    return sum(prev.values())


def flag(m,t):
    # Direct inequality formulation. True means another check is needed.
    p=m.bit_length()-1
    v=t>>(m-10)
    return bool((t%2==1 and first(v)) or t%2**(m-4)<2**(m-13) or
                any(t%2**(m-s)<2**(m-2*s-6) for s in range(5,p+1)))


def from_word(p,word):
    h=length(p)
    head='0'+word[:-1]
    v=int(head[:10],2)
    if word[-1]=='1' and first(v):
        return True
    return any('1' not in head[s:13 if s==4 else 2*s+6] for s in range(4,p+1))


def pair(m,j):
    p=m.bit_length()-1
    if j in (2,3,4,m):
        code=256 if j==2 else 128
        x=((code+1)<<(m-10))-1
    else:
        s=min(j-1,p)
        end=13 if s==4 else 2*s+6
        x=2**(m-1)-2-2**(m-s)+2**(m-end)
    return x,x^(1<<(m-j))


def replay():
    grid=[]
    for p in range(4,12):
        H=length(p)
        fits=inclusion(p)
        need(fits==automaton(p) and 32*fits>31*(1<<H),'coverage')
        if p<=6:
            total=0
            for code in range(1 << H):
                word=f'{code:0{H}b}'
                m=max(28,1<<p)
                t=(int(word[:-1],2)<<(m-H))|int(word[-1])
                result=from_word(p,word)
                need(flag(m,t or 2**(m-1))==result,'direct mask')
                total+=int(not result)
            need(total==fits,'exhaustive count')
        grid.append([p,H,fits,2**H-fits])
    count=0
    samples=[]
    digest=sha256()
    for m in range(28,2049):
        p=m.bit_length()-1
        H=length(p)
        for j in [*range(2,H+1),m]:
            x,y=pair(m,j)
            need(0<x<=2**(m-1) and 0<y<=2**(m-1),'domain')
            need(x^y==2**(m-j) and flag(m,x) and not flag(m,y),'essential position')
            for t in [x,y]:
                high=(t>>(m-H))%(2**(H-1))
                word=f'{high:0{H-1}b}'+str(t%2)
                need(from_word(p,word)==flag(m,t),'encoding')
                digest.update(f'{m} {j} {word}\n'.encode())
            if m==91 and j in (2,8,18,91):
                samples.append([m,j,str(x),str(y)])
            count+=1
    # Every earlier label with i>=8 and a whole address must be kept.
    old=R/'half-search.json'
    retained=0
    for m,b,i,w,u,paid in json.loads(old.read_bytes())['addresses']:
        if i<8:
            continue
        t=(w << (m-i.bit_length()+1))+int(u)
        need(flag(m,t),'screen dropped a larger sample')
        retained+=1
    return dict(scope='Screen only. Open inputs are unresolved by this rule.',
         columns=['p','readBits','certifiedWords','openWords'],grid=grid,exhaustiveWords=sum(2**r[1] for r in grid[:3]),
         firstM=28,lastM=2048,pairs=count,transcript=digest.hexdigest(),examples=samples,
         largerAddresses=retained,sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest()
              for f in [old,Path(__file__)]})


if __name__=='__main__':
    data=replay()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(data,indent=2)+'\n')
    elif not sys.argv[1:]:
        need(json.loads(OUT.read_bytes())==data,'changed')
    else:
        need(sys.argv[1:]==['--probe'],'usage')
    print(data['grid'],data['exhaustiveWords'],data['pairs'],data['largerAddresses'])
