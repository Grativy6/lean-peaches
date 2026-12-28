"""Compare closed counts, dynamic paths and full card sets. Standard Python only."""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from recover import parts,cards,edges,recover,components
from manual_counts import compute
from verify import require,ROOT,digest

def csv(v):return ','.join(map(str,v))

def build(d,opt):
    exe=d/('drawers'+str(opt))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true','-C',
                    'opt-level='+str(opt),str(ROOT/'drawers.rs'),'-o',str(exe)],timeout=90,check=True)
    return exe

def call(exe,lines):
    q=subprocess.run([exe],input='\n'.join(lines)+'\n',text=True,capture_output=True,check=True,timeout=60)
    out=q.stdout.splitlines()
    require(len(out)==len(lines) and not q.stderr,'one clean answer per request')
    return out

def agree(tools,lines):
    a,b=(call(exe,lines) for exe in tools)
    require(a==b,'Different optimized builds')
    return a

def table(n):
    # Count sorted lists with sum m and every entry at least d.
    t=[[0]*(n+2) for _ in range(n+1)]
    for d in range(n+1,0,-1):
        t[0][d]=1
        if d>n:continue
        for m in range(1,n+1):
            t[m][d]=t[m][d+1]+(t[m-d][d] if d<=m else 0)
    return tuple(tuple(row[1:]) for row in t)

def manuals(k):
    return [v for v in parts(2*k+1) if sum(x%2 for x in v)>=3]

def profile(k,P,U,O,F):
    n=2*k+1
    a=P[n]-P[n-1]-sum(P[:k])
    b=F[2*k]-(k+1)*2**(k-2)
    require((a,b)==(U[n][3],O[n][3]),'Formula vs direct recurrence')
    return b,a,(a-1).bit_length()

def mapping(a,b):
    slots={}
    offset=0
    for x in b:
        slots.setdefault(x,[]).append(offset)
        offset+=x
    out=[]
    for x in a:
        start=slots[x].pop(0)
        out.extend(range(start,start+x))
    return out

def transfer(perm,vs):
    return {sum(1<<p for i,p in enumerate(perm) if v>>i&1) for v in vs}

def verify_map(a,b,v):
    require(sorted(v)==list(range(sum(a))) and sum(a)==sum(b),'No fixed bijection')
    image={tuple(sorted([v[i],v[j]])) for i,j in edges(a)}
    require(image==set(edges(b)),'Map moves a two-drawer window')

def census(tools):
    snap=compute(90)
    obs=agree(tools,[f'count {k}' for k in range(4,91)])
    for k,line in enumerate(obs,4):
        want=profile(k,*snap)
        require(line=='counts '+' '.join(map(str,want)),(k,line,want))
    print('PASS all widths through 90, last',obs[-1])
    for k in range(4,11):
        line=agree(tools,[f'table {k}'])[0]
        out=tuple(tuple(map(int,row.split(','))) for row in line.split(';'))
        require(out==table(2*k+1),'partition grid')
        for m,row in enumerate(out):require(row[0]==snap[0][m],'partition number')
    print('PASS seven complete partition grids')
    queries=Counter()
    for k in range(4,17):
        stock=manuals(k)
        require(len(stock)==profile(k,*snap)[1],'manual list')
        tests=[]
        for i,v in enumerate(stock):
            s=csv(v)
            ans=f'manual {i} {s}'
            tests.extend([(f'manual {k} {i}',ans),(f'site {k} {csv(v[::-1])}',ans)])
        tests.append((f'manual {k} {len(stock)}','outside'))
        out=agree(tools,[x for x,y in tests])
        require(out==[y for x,y in tests],('rank or inverse rank',k))
        queries['types']+=len(stock)
    print('PASS sorted manual and reversed site round trips',queries['types'])
    # All distinct orderings by recursion, avoiding factorial copies of repeated parts.
    def reorder(xs):
        if not xs:yield ()
        for i,x in enumerate(xs):
            if i==0 or xs[i-1]!=x:
                for rest in reorder(xs[:i]+xs[i+1:]):yield (x,)+rest
    for k in range(4,12):
        stock=manuals(k)
        requests=[]
        for i,v in enumerate(stock):
            for p in reorder(v):
                requests.append((p,v,i))
        require(len(requests)==profile(k,*snap)[0],'order count')
        out=agree(tools,[f'compare {k} {csv(p)} {csv(v)}' for p,v,i in requests])
        for (p,v,i),ans in zip(requests,out):
            label,ordinal,perm=ans.split()
            require((label,int(ordinal))==('same',i),'site lost in sorting')
            x=[int(d)-1 for d in perm.split(',')]
            verify_map(p,v,x)
            if k<=8:
                prior=list(cards(p,k))
                require(transfer(x,prior)==set(cards(v,k)),'changed legal stack')
                queries['stacks']+=1
                queries['cards']+=len(prior)
        queries['orders']+=len(requests)
        diff=[]
        for i,a in enumerate(stock):
            for j in range(i+1,len(stock)):
                b=stock[j]
                d=min(x for x in set(a+b) if a.count(x)!=b.count(x))
                diff.append((f'compare {k} {csv(a)} {csv(b)}',f'different {i} {j} {d} {a.count(d)} {b.count(d)}'))
        if diff:
            require(agree(tools,[x for x,y in diff])==[y for x,y in diff],'missed mismatch')
            queries['different']+=len(diff)
    print('PASS maps, card transfers and differences',dict(queries))

def edges_and_controls(progs):
    bad=['','count','count 3','count 91','count 04','count 4 5','count +5',
         'count 5.0','count ４','site 4 3,3,2','site 4 3,3,3,','site 4 3,3,-3',
         'site 4 1,2,3,3','site 4 03,3,3','site 4 3,3,\t3','site 4 3,,3,3',
         'compare 4 3,3,3 2,2,3','manual 4 -1','manual 4 '+str(2**128),'table 11','x'*2049]
    require(agree(progs,bad)==['invalid']*len(bad),'malformed request accepted')
    require(agree(progs,['site 5 11','compare 5 3,3,5 2,9','manual 4 1','manual 90 '+str(2**128-1)])==
            ['one-odd','one-odd','outside','outside'],'index and chain controls')
    for k in (17,42,90):
        _,_,c,_=agree(progs,[f'count {k}'])[0].split()
        ids=[0,1,int(c)//2,int(c)-1]
        rows=agree(progs,[f'manual {k} {i}' for i in ids])
        queries=[]
        for i,line in zip(ids,rows):
            tag,num,chain=line.split()
            v=tuple(map(int,chain.split(',')))
            require(tag=='manual' and int(num)==i and sum(v)==2*k+1 and min(v)>=2 and
                    sum(x%2 for x in v)>=3 and sorted(v)==list(v),'ill-formed entry')
            queries.append(f'site {k} {csv(v[::-1])}')
        require(agree(progs,queries)==rows,'larger size round trip')
    print('PASS',len(bad),'invalid commands, four negative controls and twelve larger round trips')
    a,b=(3,9,9),(5,5,11)
    def summary(v):
        stack=list(cards(v,10))
        graph=recover(21,stack)
        require(set(edges(v))==graph,'recovery')
        return Counter(m.bit_count() for m in stack),components(21,graph)
    x,r=summary(a);y,t=summary(b)
    require(x==y=={9:1,10:33} and r!=t,'the equal-histogram witness')
    print('PASS 21 drawers',x,r,t,agree(progs,['compare 10 3,9,9 5,5,11'])[0])

if __name__=='__main__':
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(ROOT/'drawers.rs'))
    with TemporaryDirectory() as td:
        progs=[build(Path(td),k) for k in (0,3)]
        census(progs)
        edges_and_controls(progs)
