"""Separate threshold calculation and exhaustive tree splits. No third-party packages."""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from verify import ROOT,require,digest

def bits(n):return (n-1).bit_length()
def show(x,n):return format(x,f'0{n}b') if n else '-'
def binary(token):return '' if token=='-' else token
def csv(xs):return ','.join(map(str,xs))

def sizes(c,t,b):
    return tuple(1<<max(bits(x),b-d) for x,d in zip(c,t))

def evaluate(c,t,b):
    require(len(c)==len(t)>0 and min(c)>0 and min(t)>=0 and b>=0,'Positive groups and nonnegative limits')
    cut=max(bits(x)+d for x,d in zip(c,t))
    best=next((k for k in range(cut+1) if sum(sizes(c,t,k))<=1<<k),None)
    require((best is not None)==(sum(1<<(max(t)-d) for d in t)<=1<<max(t)),'Deadline inconsistency')
    s=sizes(c,t,b)
    r=dict(sizes=c,limits=t,width=b,bill=sum(s),available=1<<b,cut=cut,minimum=best,blocks=s)
    require((sum(s)<=1<<b)==(best is not None and best<=b),'Width mismatch')
    if sum(s)>1<<b:
        return dict(**r,status='over' if best is not None else 'never')
    # Independent coordinates. Sum preceding larger blocks and earlier ties.
    start=tuple(sum(z for j,z in enumerate(s) if z>x or (z==x and j<i)) for i,x in enumerate(s))
    widths=tuple(bits(x) for x in s)
    head=tuple(show(x//z,b-k) for x,z,k in zip(start,s,widths))
    for i,(v,m,k,prefix) in enumerate(zip(start,s,widths,head)):
        require(v%m==0 and v+m<=1<<b and m>=c[i] and b-k<=t[i],'Invalid position')
        require(all(not binary(prefix).startswith(binary(j)) for j in head if j!=prefix) and head.count(prefix)==1,
                'Overlapping blocks')
    return dict(**r,status='fit',start=start,tails=widths,head=head)

def request(c,t,b):return f'{b} {csv(c)} {csv(t)}'

def describe(r):
    price=f"{r['bill']} {r['available']} {r['cut']} "
    price+=str(r['minimum']) if r['minimum'] is not None else 'never'
    return ('fit '+price+' '+csv(r['head']) if r['status']=='fit' else 'over '+price)

def observe(r,text):
    if r['status']!='fit':return 'unavailable'
    for i,token in enumerate(r['head']):
        pre=binary(token)
        if text.startswith(pre):
            d=len(pre)
            if len(text)<r['width']:return f'total {i} {d}'
            x=int(text[d:] or '0',2)
            tag='ledger' if x<r['sizes'][i] else 'unused'
            return f'{tag} {i} {d} {x}'
    return 'wait' if any(binary(p).startswith(text) for p in r['head']) else 'unassigned'

def packet(r,i,j):
    if r['status']!='fit':return 'unavailable'
    if i>=len(r['sizes']) or j>=r['sizes'][i]:return 'absent'
    h=r['head'][i]
    tail=show(j,r['tails'][i])
    return f"packet {h} {tail} {binary(h)+binary(tail) or '-'}"

@lru_cache(maxsize=160000)
def tree(groups,b):
    if not groups:return True
    if len(groups)==1:return groups[0][0]<=1<<b
    if b==0 or any(t==0 for _,t in groups):return False
    for mask in range(1<<len(groups)):
        if all(tree(tuple((n,t-1) for i,(n,t) in enumerate(groups) if ((mask>>i)&1)==side),
                    b-1) for side in (0,1)):return True
    return False

def build(d,opt):
    output=d/f'panel{opt}'
    subprocess.run(['rustc','-C','overflow-checks=true','--edition=2021','-Dwarnings','-C',f'opt-level={opt}',
                    str(ROOT/'stop.rs'),'-o',str(output)],timeout=90,check=True)
    return output

def compare(programs,batch):
    if not batch:return
    text='\n'.join(k for k,v in batch)+'\n'
    for prog in programs:
        p=subprocess.run([prog],input=text,capture_output=True,text=True,timeout=45,check=True)
        answers=p.stdout.splitlines()
        require(len(answers)==len(batch) and not p.stderr,'One answer per line')
        for (cmd,y),v in zip(batch,answers):
            require(y==v,(prog.name,cmd,y,v))


def probe(progs):
    counts=Counter()
    batch=[]
    for n in range(1,5):
        for c in product(range(1,5 if n<4 else 3),repeat=n):
            for t in product(range(4 if n<4 else 3),repeat=n):
                for b in range(6):
                    r=evaluate(c,t,b)
                    counts[r['status']]+=1
                    require(tree(tuple(zip(c,t)),b)==(r['status']=='fit'),(c,t,b,r))
                    q=request(c,t,b)
                    batch.append(('plan '+q,describe(r)))
                    if n<=3 and max(c)<=3 and b<=4 and r['status']=='fit':
                        for i,size in enumerate(c):
                            for j in range(size+1):
                                batch.append((f'write {q} {i} {j}',packet(r,i,j)))
                                counts['write']+=1
                        for depth in range(b+1):
                            for x in range(1<<depth):
                                part=show(x,depth)
                                answer=observe(r,binary(part))
                                batch.append((f'read {q} {part}',answer))
                                counts[answer.split()[0]]+=1
                    if len(batch)>3000:
                        compare(progs,batch)
                        batch=[]
    compare(progs,batch)
    print('PASS exhaustive tree search and partial messages',dict(counts))

def selected(progs):
    queries=[((1,4,10,12,8),(3,)*5,6),((1,4,3),(3,)*3,3),((1,6,10,4),(2,)*4,5),
             ((1,6,10,4),(3,)*4,5),((1,2,3),(1,)*3,84),((1,),(0,),0),((1_000_000,),(0,),84),
             ((1_000_000,)*128,(64,)*128,84),((1,)*128,(7,)*128,7),((2,)*128,(6,)*128,8),
             ((4,2,2),(1,2,2),3),((4,2,2),(2,1,2),3)]
    batch=[]
    for c,t,b in queries:
        r=evaluate(c,t,b);q=request(c,t,b)
        print(len(c),'groups, width',b,r['status'],'charge',r['bill'],'minimum',r['minimum'])
        batch.append(('plan '+q,describe(r)))
        for i in {0,len(c)-1}:
            for j in {0,c[i]-1,c[i]}:
                line=packet(r,i,j)
                batch.append((f'write {q} {i} {j}',line))
                if line.startswith('packet'):
                    msg=binary(line.split()[-1])
                    for k in range(b+1):
                        short=msg[:k]
                        batch.append((f"read {q} {short or '-'}",observe(r,short)))
        for s in ['', '0'*b, '1'*b]:
            batch.append((f"read {q} {s or '-'}",observe(r,s)))
    bad=['','plan','plan 4 0 1','plan 1 1,1 1','plan 01 1 0','plan 2 +1 0','plan -1 1 2','plan 2 1, 1,1',
         'plan 85 1 0','plan 84 1 65','plan 2 1000001 1','write 2 1 1 129 1','write 2 1 1 0 1000001',
         'read 2 1 0 000','read 0 1 1 0','read 3 1 1 10Z','read 1 1 1 --','plan 2 1\t1','plan 1 １ 0',
         'read 1 1 0 0 more','x'*2049,'plan 3 '+csv((1,)*129)+' '+csv((1,)*129)]
    compare(progs,batch+[(x,'invalid') for x in bad])
    print('PASS boundary and applied requests',len(batch),'malformed controls',len(bad))

if __name__=='__main__':
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(ROOT/'stop.rs'))
    with TemporaryDirectory() as tmp:
        tools=[build(Path(tmp),o) for o in (0,3)]
        probe(tools)
        selected(tools)
