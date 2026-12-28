"""Independent card recurrence, stock cap extremes, and exhaustive small packets."""
from functools import lru_cache
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from collections import Counter
from math import gcd,prod
from itertools import combinations_with_replacement
from recover import parts, cards
from verify import ROOT, require

LIMIT = 191
MAX = 1 << 108

def build(d, level):
    p = d / ('stock'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'stock.rs'),'-o',str(p)],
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

def packet(stock,v):return f'quote {stock} {csv(v)}'

def expected(v,m,odd,n):
    d=Counter(v)
    h=max(v)
    j=max((x for x in v if x<h),default=0)
    quota=sum(odd)+2*(m-1)
    return f"fit {h} {j} {d[h]} {d[j]} {gcd(*v)} {m} {quota} {'enough' if n>=quota else 'short'} {csv(odd)}"

def factors(m,least=2):
    if m==1:yield ();return
    for a in range(least,m+1):
        if m%a==0:
            for tail in factors(m//a,a):yield (a,)+tail

def small_box(progs):
    # Enumerate every legal factor list within the observed length.
    # M<=4 since each entry is at least 2*M, all are at most 8.
    valid={}
    for slips in range(6,11):
        for a in parts(slips):
            if len(a)<3 or len(a)%2==0:continue
            odds=tuple(2*i-1 for i in a)
            for m in range(1,5):
                t=odds+(() if m==1 else (2*m-2,))
                found,(_,v)=observed(t)
                require(m==found,'wrong multiplier')
                if max(v)<=8:
                    require(v not in valid,'ambiguous')
                    valid[v]=(m,odds)
    bags=[v for d in range(11) for v in combinations_with_replacement(range(1,9),d)]
    rejected=Counter()
    for v,out in zip(bags,agree(progs,[packet(17,v) for v in bags])):
        if v in valid:require(out==expected(v,*valid[v],17),('box',v,out))
        else:
            require(out.startswith('refuse '),(v,out))
            rejected[out]+=1
    print('PASS full box',len(bags),'bags with up to 10 slips marked 1 to 8, accepted',len(valid))
    print('Refusals',dict(sorted(rejected.items())))

def test(progs):
    direct=cards_seen=0;groups={};sizes=0
    req=[];truth=[];forms=Counter()
    def flush():
        for a,b,d in zip(req,truth,agree(progs,req)):require(b==d,(a,b,d))
        req.clear();truth.clear()
    for t in catalog(45):
        m,(_,v)=observed(t)
        if sum(t)<=23:
            f,n=explicit(t);direct+=1;cards_seen+=n
            require((m,v)==(f[0],f[1][1]),t)
        odd=tuple(x for x in t if x%2)
        cap=sum(odd)+2*(m-1)
        require(groups.setdefault(v,(m,odd))==(m,odd),'hidden alias')
        require((sum(t)==cap)==(len(t)-len(odd)<=1) and sum(t)<=cap,'bad cap')
        x,y=sorted(set([0,*v]),reverse=True)[:2]
        forms[('flat' if y==0 else 'small twin' if x==3*(x-y) else 'wide' if v.count(x)==v.count(y) else 'tall')]+=1
        req.extend([packet(cap,v),packet(cap-1,v[::-1]),'make '+str(m)+' '+csv(odd[::-1])])
        truth.extend([expected(v,m,odd,cap),expected(v,m,odd,cap-1),csv(v)])
        sizes+=1
        if len(req)>=2400:flush()
    flush()
    signatures={(prod(x//2+1 for x in t if x%2==0),tuple(x for x in t if x%2)) for t in catalog(45)}
    require(set(groups.values())==signatures and len(groups)==len(signatures),'signature inventory')
    require((direct,cards_seen,sizes)==(260,75199,33727),'frozen inventory changed')
    print('PASS both builds at and one below the cap and inverse mail generation',sizes,'offices',len(groups),'envelopes')
    print('PASS direct',direct,'stacks and',cards_seen,'cards. Profiles',dict(sorted(forms.items())))
    choices=0
    for m in range(1,201):
        sets=list(factors(m))
        require(all(prod(a)==m and (not a or min(a)>=2) for a in sets),'bad factor')
        choices+=len(sets)
        lengths=[sum(2*x-2 for x in a) for a in sets]
        require(max(lengths)==2*m-2 and lengths.count(max(lengths))==1,'non-sharp')
    print('PASS',choices,'unordered completions across scale 1 through 200')
    small_box(progs)
    for a,b in [((2,3,3,3,21,21),(11,11,31)),((2,2,2,3,21,21),(6,7,7,31))]:
        pair=[]
        for t in [a,b]:
            m,(_,v)=observed(t);h,j=sorted(set(v),reverse=True)[:2]
            p=expected(v,m,tuple(x for x in t if x%2),sum(t))
            require(agree(progs,[packet(sum(t),v)])==[p],t)
            pair.append(((sum(t),len(v),h,j,v.count(h)),v.count(j),m))
        require(pair[0][0]==pair[1][0] and pair[0][1]!=pair[1][1] and pair[0][2]!=pair[1][2],pair)
        print('PASS paired ambiguity',pair)
    for m,o in [(1,(3,3,373)),(MAX//2,(3,3,3)),(1<<92,(3,3,5)),(5,(3,)*95)]:
        base,(_,v)=observed(o)
        require(base==1,'odd office')
        b=tuple(x*m for x in v);cap=sum(o)+2*(m-1)
        require(agree(progs,[packet(cap,b),packet(cap-1,b),'make '+str(m)+' '+csv(o)])
          ==[expected(b,m,o,cap),expected(b,m,o,cap-1),csv(b)],'boundary')
    bad={'outside':[packet(1,(1,)*192),packet(1,(MAX+1,)),packet(1<<128,(2,)*6),
                'make 1 3,3,375','make '+str(MAX)+' 3,3,3'],
         'syntax':['','quote','quote 00 1','quoTe 1 -','make 3 3 3','quote 7','quote - 1',
                   'quote 1 0','quote 1 01','quote 1 1,,2','quote 1 1,','quote 1 １',
                   'quote 2 3 ','quote  1 1','x'*7002,'quote 1 -\x00','quote 1 -\t'],
         'shape':['make 1 -','make 2 3,3','make 0 3,3,3','make 2 5,4,3','make 2 3,1,3'],
         'refuse empty':['quote 0 -']}
    for label,lines in bad.items():
        for q,a in zip(lines,agree(progs,lines)):require(a==label,(q[:50],a,label))
    for prog in progs:
        require(subprocess.check_output([prog],input=b'quote 3 \xff\nmake 1 3,3,3\r\nquote 9 2,2,2,2,2,2',
          timeout=5)==b'syntax\n2,2,2,2,2,2\nfit 2 0 6 0 2 1 9 enough 3,3,3\n','wire')
    print('PASS four larger cases,',sum(map(len,bad.values())),'negative controls and stream boundaries')

if __name__=='__main__':
    with TemporaryDirectory() as td:test([build(Path(td),n) for n in [0,3]])
