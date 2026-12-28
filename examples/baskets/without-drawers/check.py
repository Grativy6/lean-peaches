"""Independently count actual cards, exercise both Rust builds and edit one entry."""
from functools import lru_cache
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from collections import Counter
from recover import parts, cards
from verify import ROOT, require

LIMIT = 191
MAX = 1 << 108

def build(d, level):
    p = d / ('clerk'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'clerk.rs'),'-o',str(p)],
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
def read(u,v):return 'read '+csv(u)+' '+csv(v)
def reply(m,t):return 'manual '+str(m)+' '+str(sum(t))+' '+str(sum(t)//2)+' '+csv(sorted(t))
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

def edits(pair):
    for j in [0,1]:
        def update(r):
            return key(pair[0],r) if j else key(r,pair[1])
        bag=pair[j]
        choices=sorted({1,2,3,5,7,17,42,*bag,*(x+1 for x in bag)})
        for x in choices:yield 'add',update(bag+(x,))
        for y in set(bag):
            i=bag.index(y);rest=bag[:i]+bag[i+1:]
            yield 'drop',update(rest)
            for x in choices:
                if x!=y:yield 'replace',update(rest+(x,))

def test(progs):
    book={};known=[];stacksize=0;req=[];expect=[]
    for t in catalog(43):
        m,pair=observed(t)
        require(pair not in book,('collision',t,book.get(pair)))
        book[pair]=t
        u,v=pair
        req.extend(['make '+csv(t[::-1]),read(u[::-1],v[1:]+v[:1])])
        expect.extend([read(u,v),reply(m,t)])
        if sum(t)<=23:
            e,size=explicit(t);stacksize+=size
            require((m,pair)==e,('direct',t))
            known.append(pair)
    require((len(book),len(known),stacksize)==(23274,260,75199),'inventory')
    comparisons=agree(progs,req)
    for x,y,z in zip(req,comparisons,expect):require(y==z,(x,y,z))
    print('PASS',len(book),'profiles through 43 drawers from card-state recurrence')
    print('PASS',len(known),'explicit stacks,',stacksize,'legal cards through 23 drawers')
    counts=Counter();tests=set()
    for pair in known:
        for edit,changed in edits(pair):
            # Even factors use exactly one drawer per entry. Odd factors use
            # two per entry less one per factor, with at least three factors.
            require(len(changed[0])+2*len(changed[1])-3<=43,'outside independent inventory')
            require(changed not in book,(edit,pair,changed,book.get(changed)))
            counts[edit]+=1;tests.add(read(*changed))
    probes=sorted(tests)
    rejects=Counter(agree(progs,probes))
    require(all(r.startswith('refuse ') for r in rejects),rejects)
    print('PASS sampled one-slip edits from direct profiles',dict(sorted(counts.items())))
    print('PASS distinct edits',len(probes),dict(sorted(rejects.items())))
    large=[(2,)*92+(3,3,5),(3,3,373),(2,3,3,3,4,4,6),(3,)*63,(3,)*95]
    for t in large:
        m,(a,b)=observed(t)
        require(agree(progs,['make '+csv(t),read(a,b)])==[read(a,b),reply(m,t)],t)
        print('PASS larger',sum(t),'drawers',len(a)+len(b),'slips M',m,'peak',max(a+b))
    for n in range(2,67):
        m,v=(2*n,4*n)
        line=read((n,n),(v,)*6)
        require(agree(progs,[line])==['refuse scale'],(line,m))
    print('PASS 65 scaled counterfeits')
    bad={'outside':['make '+csv((2,)*93+(3,3,3)),'make 3,3,375',read((1,)*192,()),
            read((MAX+1,),()),read((MAX,)*190,(MAX,MAX)),read((10**100,),())],
         'syntax':['','read','make','reaD - -','make 3 3 3','read -','read 0 -',
            'read 01 22','read 1,,2 1','read 1 2,','read - - ','read - １','read  1 1',
            'read 2 0','x'*7002,'read 1 -\x00','read 1 -\t'],
         'shape':['make -','make 3,3','make 4,5','make 3,1,3','make 3,3,3,3'],
         'refuse width':[read((),(MAX,)),read((1,MAX),()),read((2,2,2),())],
         'refuse ratio':[read((2,3),())],
         'refuse multiplicity':[read((1,1,1,2),()),read((),(2,3))],
         'refuse parity':[read((),()),read((),(2,2)),read((),(2,)*8),read((MAX,MAX),())],
         'refuse scale':[read((MAX//4,MAX//4),(MAX,)*6)]}
    for ans,lines in bad.items():
        for req,out in zip(lines,agree(progs,lines)):require(ans==out,(req[:150],out,ans))
    for p in progs:
        require(subprocess.check_output([p],input=b'read - \xff\nmake 3,3,3\r\nread - 2,2,2,2,2,2',
            timeout=5)==b'syntax\nread - 2,2,2,2,2,2\nmanual 1 9 4 3,3,3\n','framing')
    print('PASS',sum(map(len,bad.values())),'rejection and boundary trials, plus stream framing')
if __name__=='__main__':
    with TemporaryDirectory() as td:test([build(Path(td),k) for k in (0,3)])
