"""Direct card counts, integer brackets, both Rust builds and the two office witnesses."""
from functools import lru_cache
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from collections import Counter
from math import isqrt
from recover import parts, cards
from verify import ROOT, require

MAX = (1 << 64)-1

def build(d, level):
    p = d / ('reader'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'reader.rs'),'-o',str(p)],
                   check=True,timeout=60)
    return p

def agree(progs,lines):
    payload=('\n'.join(lines)+'\n').encode()
    results=[]
    for p in progs:
        run=subprocess.run([p],input=payload,capture_output=True,check=True,timeout=60)
        require(not run.stderr,run.stderr[:400])
        results.append(run.stdout.decode('ascii').splitlines())
    require(len(results[0])==len(lines) and results[0]==results[1],'Rust divergence')
    return results[0]

def csv(v):return ','.join(map(str,v)) or '-'
def key(u,v):return tuple(sorted(u)),tuple(sorted(v))

# State (cost, prior selected) carries the number of words and the per-position
# selection totals. At each step a second consecutive omission is forbidden.
@lru_cache(None)
def local(n):
    frontier={(0,True):(1,())}
    for i in range(n):
        nxt={}
        for (weight,previous),(ways,hits) in frontier.items():
            for take in (False,True):
                if not take and not previous:continue
                state=(weight+int(take),take)
                add=hits+(ways*int(take),)
                num,tallies=nxt.get(state,(0,(0,)*(i+1)))
                nxt[state]=num+ways,tuple(x+y for x,y in zip(tallies,add))
        frontier=nxt
    cost=min(w for w,_ in frontier)
    def layer(w):
        rows=[r for (z,_),r in frontier.items() if z==w]
        return sum(r[0] for r in rows),tuple(map(sum,zip(*(r[1] for r in rows))))
    return cost,layer(cost),layer(cost+1)

def observed(t):
    # Combine two independent blocks, either one may spend the spare blank.
    k,p,q,a,b=0,1,0,(),()
    for n in t:
        cost,(r,u),(s,v)=local(n)
        k+=cost
        a,b=(tuple(x*r for x in a)+tuple(x*p for x in u),
             tuple(x*r+y*s for x,y in zip(b,a))+tuple(x*p+y*q for x,y in zip(v,u)))
        p,q=p*r,q*r+p*s
    require(k+1<=sum(t)//2,'No spare observation layer')
    return p,key((x for x in a if 0<x<p),(y for x,y in zip(a,b) if x==0))

def explicit(t):
    n=sum(t)
    stack=list(cards(t,n//2))
    require(len(stack)==len(set(stack)),'Repeated card')
    lo=min(c.bit_count() for c in stack)
    cheap=[c for c in stack if c.bit_count()==lo]
    nextrow=[c for c in stack if c.bit_count()==lo+1]
    def count(row,i):return sum((c>>i)&1 for c in row)
    a=[count(cheap,i) for i in range(n)]
    return (len(cheap),key((x for x in a if 0<x<len(cheap)),
                (count(nextrow,i) for i,x in enumerate(a) if x==0))),len(stack)

def catalog(stop):
    for n in range(9,stop+1,2):
        for t in parts(n):
            if sum(x%2 for x in t)>=3:yield t

def oracle(h,j):
    # Integer roots via discriminants, independent of the binary-search implementation.
    if h<=j:return 'none 0 0 0 0 0'
    gap=h-j
    c=isqrt(h//gap)
    d=(isqrt(8*h//gap+1)-1)//2 if gap%2==0 else 0
    full=gap if c>=2 and c*c*gap==h else 0
    half=gap//2 if d>=1 and d*(d+1)*gap==2*h else 0
    tag=['none','one','ask'][int(full!=0)+int(half!=0)]
    return f'{tag} {gap} {c} {d} {full} {half}'

def bracket(v,scale,p,root):
    return scale*root*(root+p)<=v<scale*(root+1)*(root+1+p)

def tiny(progs):
    # Generate real cards for a single maximal odd chain with two shortest
    # companions. Scaling by m can always be realized by an even-chain factor.
    # A length factor >=46 already contributes >=23*24 in units of m.
    outcomes={}
    for a in range(2,46):
        n,(_,v)=observed((2*a-1,3,3))
        require(n==1,'minimum')
        high,nextval=sorted(set((0,)+v),reverse=True)[:2]
        for m in range(1,512//high+1):
            outcomes.setdefault((high*m,nextval*m),set()).add(m)
    counts=Counter()
    for lo in range(0,513,32):
        pairs=[(h,j) for h in range(lo,min(lo+32,513)) for j in range(513)]
        out=agree(progs,[f'read {h} {j}' for h,j in pairs])
        for (h,j),got in zip(pairs,out):
            require(got==oracle(h,j),(h,j,got))
            tag,g,c,d,x,y=got.split()
            require({int(t) for t in (x,y) if t!='0'}==outcomes.get((h,j),set()),('card oracle',h,j,got))
            if h>j:
                require(bracket(h,int(g),0,int(c)),'square bracket')
                if int(g)%2==0:require(bracket(h,int(g)//2,1,int(d)),'triangle bracket')
            counts[tag]+=1
    print('PASS both builds on every pair in 0..512 against recurrence witnesses and arithmetic',counts.total(),dict(sorted(counts.items())))

def headers(progs):
    pairs=set();direct=cards_seen=records=0;matches={};short={};a=b=None
    for t in catalog(51):
        records+=1
        m,(u,v)=observed(t)
        if sum(t)<=23:
            raw,k=explicit(t)
            require(raw==(m,(u,v)),t)
            direct+=1;cards_seen+=k
        h,j=sorted(set((0,)+v),reverse=True)[:2]
        bit=v.count(h)==v.count(j)
        pairs.add((h,j,m,bit))
        narrow=(sum(t),h,j)
        full=(sum(t),len(v),h,j,v.count(h))
        if short.setdefault(narrow,m)!=m and a is None:a=narrow
        if matches.setdefault(full,m)!=m and b is None:b=full
    require((records,direct,cards_seen)==(97283,260,75199),'card inventory')
    require(a[0]==37 and b[0]==51,(a,b))
    cases=sorted(pairs)
    calls=[];values=[]
    for (h,j,m,bit),reply in zip(cases,agree(progs,[f'read {h} {j}' for h,j,_,_ in cases])):
        require(reply==oracle(h,j),'bracket')
        tag,g,c,d,full,half=reply.split()
        require(str(m) in (full,half),'observed value')
        if tag=='ask':
            calls.append(f'answer {h} {j} '+('yes' if bit else 'no'))
            values.append('scale '+str(m))
    require(agree(progs,calls)==values,'answer price')
    print('PASS',records,'manuals through 51 drawers,',len(cases),'distinct height, scale and bit observations,',len(calls),'asking')
    print('PASS explicit card enumeration',direct,cards_seen,'and first matches',a,b)

def witnesses(progs):
    c,d=1,1;terms=[]
    while True:
        c,d=3*c+2*d+1,4*c+3*d+1
        if d>2**32-1:break
        terms.append((c,d))
    checks=0
    for (c,d),line in zip(terms,agree(progs,[f'make {c} {d}' for c,d in terms])):
        tag,low,high,*shapes=line.split()
        rows=[tuple(map(int,s.split(','))) for s in shapes]
        require(tag=='pair' and len(rows)==4 and int(low)==4*d+5 and int(high)==8*c+3,'prices')
        for i,t in enumerate(rows):
            require(sum(t)==(int(low) if i<2 else int(high)) and min(t)>=2,'cost')
            a=tuple(n//2+1 for n in t if n%2)
            m=1
            for n in t:
                if n%2==0:m*=n//2+1
            require(len(a)==3 and m==[2,1,8,4][i],'factors')
            height=m*((max(a)+1)**2//4)
            price=m*(1 if max(a)%2 else 2)
            require(height//price==c*c and height==price*c*c and price==(2 if i<2 else 8),'heights')
            if i>=2:require(sum(a)==4*c and a.count(max(a))*(1+(max(a)%2==0))==2,'same info')
            if c<=6:
                z,(_,v)=observed(t)
                hh,jj=sorted(set(v),reverse=True)[:2]
                require((z,hh,jj)==(m,height,height-price),'direct row')
            checks+=1
    print('PASS',len(terms),'recurrence steps within reader range,',checks,'actual length lists, last',terms[-1])

def edges(progs):
    gap=1<<49;h,j=36*gap,35*gap
    require(h!=h+1 and float(h)==float(h+1),'binary64 trap')
    require(oracle(h,j).startswith('ask ') and oracle(h+1,j).startswith('none '),'trap verdict')
    print('Precision pair',h,j,oracle(h,j),'versus',h+1,j,oracle(h+1,j))
    tests=[(h,j),(h+1,j),(MAX,MAX),(MAX,MAX-1),(MAX,MAX-2),(MAX-1,0),
           (1<<63,0),((2**32-1)**2,(2**32-1)**2-1)]
    for k in range(1,64):
        for a in [-1,0,1]:
            for b in [0,1,2,1<<(k-1)]:
                if (1<<k)+a>=b:tests.append(((1<<k)+a,(1<<k)+a-b))
    actual=agree(progs,[f'read {a} {b}' for a,b in tests])
    for (a,b),out in zip(tests,actual):require(out==oracle(a,b),(a,b,out))
    bad={'outside':[f'read {MAX+1} 1',f'make {2**32} 9','make 6 4294967296'],
         'syntax':['','read','READ 8 6','read 02 1','read +8 6','read -8 6','read 1 -1',
             'read 5 2 1','read 2  0','read 1 ０','read 1\t0','read 72 70\0','x'*97,
             'answer 72 70 maybe','make 8.0 9','make 35,49'],
         'no-question':['answer 0 0 no','answer 5 2 yes','answer 36 35 no','answer 6 4 yes'],
         'miss':['make 1 1','make 0 0','make 5 8','make 8 6','make 6 7','make 35 48','make 4294967295 4294967295']}
    for msg,lines in bad.items():
        for req,out in zip(lines,agree(progs,lines)):require(out==msg,(req,msg,out))
    for prog in progs:
        require(subprocess.check_output([prog],input=b'read 2 \xff\nread 72 70\r\nanswer 72 70 no',
           timeout=5)==b'syntax\nask 2 6 8 2 1\nscale 2\n','wire')
    print('PASS',len(tests),'wide comparisons,',sum(map(len,bad.values())),'controls plus framing')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        progs=[build(Path(td),p) for p in [0,3]]
        tiny(progs);headers(progs);witnesses(progs);edges(progs)
