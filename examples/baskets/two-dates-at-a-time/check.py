"""Read a comparison forest or a separating word as a checkable witness."""
from itertools import product,islice,combinations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt):
    src=Path(__file__).resolve().parent/'rust/calendar.rs'
    exe=d/f'reader{opt}'
    subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={opt}',src,
                    '-o',exe],check=True,timeout=45)
    print('calendar.rs',sha256(src.read_bytes()).hexdigest(),'opt',opt,flush=True)
    return exe

def call(exe,lines):
    p=subprocess.run([exe],text=True,capture_output=True,input='\n'.join(lines)+'\n',
                     check=True,timeout=40)
    replies=p.stdout.splitlines()
    check(not p.stderr and len(replies)==len(lines),'reader protocol')
    return replies

def encode(t,es):
    return ' '.join([str(t)]+[f'{a+1}-{b+1}' for a,b in es])

def schedules(t):
    pairs=list(combinations(range(t),2))
    for code in range(1<<len(pairs)):
        yield t,[pair for i,pair in enumerate(pairs) if code>>i&1]

def stretches():
    for n in range(4):
        for pairs in product(list(product(range(3),repeat=2)),repeat=n):
            yield 3,list(pairs)
    for t in [7,17,32,64]:
        chain=[(k-1,k) for k in range(1,t)]
        yield t,chain
        yield t,[(0,k) for k in range(1,t)]
        yield t,list(combinations(range(t//2),2))+list(combinations(range(t//2,t),2))
        yield t,chain[::2]+chain[::-1]+chain[::2]
        yield t,[(0,1)]*4096

def parse(x):
    status,bits,keep,extra=x.split()
    dates=[] if keep=='-' else [int(z)-1 for z in keep.split(',')]
    links=[] if extra=='-' else [tuple(int(w)-1 for w in z.split('-')) for z in extra.split(',')]
    return status,bits,dates,links

def close(t,edges):
    # Flood from each unallocated point. No assumptions about edge order.
    adj=[set([i]) for i in range(t)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    groups=[]
    todo=set(range(t))
    while todo:
        stack=[min(todo)]
        group=set()
        while stack:
            x=stack.pop()
            if x not in group:
                group.add(x)
                stack.extend(adj[x]-group)
        todo-=group
        groups.append(group)
    return groups

def play(word,n):
    for i in range(n):
        for b in [0,1]:
            yield i,tuple((1<<i)|(1<<((i+(1 if int(x)^b else -1))%n)) for x in word)

def witness(word,n,edges):
    # Check all histories of the two-phase sender, using actual missing pairs.
    data=list(play(word,n))
    for a,b in edges:
        seen={}
        for i,row in data:seen.setdefault((row[a],row[b]),set()).add(i)
        check(all(len(ids)>=2 for ids in seen.values()),'pair witness')
    check(len({r for _,r in data})==len(data),'full reveal')

def assert_case(t,es,s):
    verdict,word,keep,extra=parse(s)
    groups=close(t,es)
    k=len(groups)
    check(verdict==('linked' if k==1 else 'split'),'components')
    check(len(word)==t and word==''.join('0' if i in groups[0] else '1' for i in range(t)),'cut')
    check(all(0<=i<len(es) for i in keep) and len(set(keep))==len(keep)==t-k,'subset')
    forest=[es[i] for i in keep]
    check(close(t,forest)==groups,'component loss')
    check(len(extra)==k-1 and all(0<=x<t and 0<=y<t for x,y in extra),'addition cost')
    check(len(close(t,forest+extra))==1,'proposed links')
    if k>1:
        check(all(word[a]==word[b] for a,b in es),'missing edge')
        witness(word,3,es)
    if t<=6:
        # Each root-pinned coloring is a separate potential challenge.
        quiet=sum(all((v>>a&1)==(v>>b&1) for a,b in es) for v in range(0,1<<t,2))
        check(quiet==1<<(k-1),'colorings')
        check((quiet==1)==(verdict=='linked'),'threshold')
    return k

def test(exes,rows):
    it=iter(rows)
    hist=Counter()
    while batch:=list(islice(it,2048)):
        inputs=[encode(*r) for r in batch]
        left,right=(call(x,inputs) for x in exes)
        check(left==right,'optimization')
        for (t,e),s in zip(batch,left,strict=True):
            hist[assert_case(t,e,s)]+=1
    print('PASS',sum(hist.values()),'schedules. Components to frequency',sorted(hist.items()),flush=True)
    return sum(hist.values())

if __name__=='__main__':
    with TemporaryDirectory() as td:
        exes=[build(Path(td),opt) for opt in (0,3)]
        total=0
        for t in range(2,7):total+=test(exes,schedules(t))
        check(total==33866,'simple inventory')
        total+=test(exes,stretches())
        bad=['','1','0 0-0','65 1-2','4 0-2','4 3-5','4 02-3','4 1--2','4 1','4 -',
             '4 +1-2','4 1-٢','17 1-2-3','4 2-3 '+'1-1 '*4096]
        for e in exes:check(call(e,bad)==['invalid']*len(bad),'syntax rejection')
        print('PASS',len(bad),'invalid and',total,'valid per build')
        left=list(combinations(range(8),2))+list(combinations(range(8,17),2))
        for record in [left,[(0,k) for k in range(1,17)]]:
            answer=call(exes[0],[encode(17,record)])[0]
            print(len(record),'review slots at 17 dates:',answer)
            if answer.startswith('split'):witness(parse(answer)[1],17,record)
        print('PASS explicit two-phase counterexample also on 17 receipts.')
