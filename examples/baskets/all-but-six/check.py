"""A direct lock and budget search, a witness inspector and the original slot reader."""
from itertools import product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='cover'):
    src=Path(__file__).resolve().parent/'rust'/(srcname+'.rs')
    exe=d/f'{srcname}{opt}'
    subprocess.run(['rustc','-Dwarnings','--edition=2021','-C','overflow-checks=yes','-C',f'opt-level={opt}',src,
                    '-o',exe],check=True,timeout=45)
    print(src.name,sha256(src.read_bytes()).hexdigest(),'opt',opt,flush=True)
    return exe

def call(exe,lines):
    p=subprocess.run([exe],text=True,capture_output=True,input='\n'.join(lines)+'\n',
                     check=True,timeout=40)
    replies=p.stdout.splitlines()
    check(not p.stderr and len(replies)==len(lines),'reader protocol')
    return replies


def names(v):return ','.join(map(str,v)) or '-'


modes=['advertised','usable']
target=set(range(16))-{6}
def ask(k,mode,w):return f'cover {k} {mode} {names(w)}'
def flags(z):return ''.join(map(str,z)) or '-'

def actual(k,w,mask,p,a):
    fixed=[x for x,l in zip(w,mask,strict=True) if l]
    bad=w.count(0)
    full=set(range(1,k+1))
    gaps=len(full-set(fixed));missing=len(full-set(w));free=len(w)-len(fixed)
    return (0 in fixed)+2*(gaps>free+a)+4*(bad>p)+8*(missing>p+a)

def decode(k,mode,w,response):
    verdict,*entries=response.split()
    check(verdict in ('complete','partial'),'status')
    out={}
    for item in entries:
        code,p,a,raw=item.split(':')
        z,p,a=int(code),int(p),int(a)
        mask=[] if raw=='-' else list(map(int,raw))
        check(z in target and z not in out and len(mask)==len(w) and set(mask)<={0,1},'row')
        limit=len(w)-sum(mask) if mode=='usable' else len(w)
        check(0<=p<=limit and 0<=a<=k,'budgets')
        check(actual(k,w,mask,p,a)==z,'unearned alert')
        out[z]=dict(locks=mask,rechecks=p,additions=a)
    check(list(out)==sorted(out) and bool(entries),'order')
    check((verdict=='complete')==(set(out)==target),'verdict')
    return out

def direct(k,w):
    # Inspect every actual mask and pair of caps. No sorting by frequency here.
    n=len(w)
    results=[set(),set()];count=0
    for mask in product((0,1),repeat=n):
        for p,a in product(range(n+1),range(k+1)):
            score=actual(k,w,mask,p,a)
            results[0].add(score)
            if p+sum(mask)<=n:results[1].add(score)
            count+=1
    return results,count

def previous(k,w,mapping):
    return [(f"audit {k} {e['rechecks']} {e['additions']} {names(w)} {flags(e['locks'])}",code)
            for code,e in mapping.items()]

def compare(tools,prior,rows,hist):
    requests=[ask(k,mode,w) for k,mode,w,_ in rows]
    replies=call(tools[0],requests)
    check(replies==call(tools[1],requests),'build agreement')
    back=[]
    for result,(k,mode,w,expected) in zip(replies,rows,strict=True):
        tested=decode(k,mode,w,result)
        seen=set(tested)
        if expected is not None:check(seen==expected,('wrong enumeration',k,mode,w,seen,expected))
        enough=({7,9} if mode=='advertised' else {2,7,9})<=seen
        check(enough==(seen==target),'probe theorem')
        back.extend(previous(k,w,tested))
        hist[mode]+=1
        hist['complete '+mode]+=int(enough)
        hist['witnesses']+=len(tested)
    for start in range(0,len(back),2000):
        batch=back[start:start+2000]
        for (_,code),reply in zip(batch,call(prior,[u[0] for u in batch]),strict=True):
            check(reply.startswith(f'score {code} '),'prior reader disagreed')
    rows.clear()

def small(tools,prior):
    rows=[];counts=Counter()
    for n in range(5):
        for k in range(5):
            for w in product(range(k+2),repeat=n):
                answers,work=direct(k,w)
                counts['inputs']+=1;counts['settings']+=work
                for mode,out in zip(modes,answers,strict=True):
                    rows.append((k,mode,w,out))
                if len(rows)>=512:compare(tools,prior,rows,counts)
    if rows:compare(tools,prior,rows,counts)
    print('PASS all small ordered files',dict(counts),flush=True)

def templates(tools,prior):
    group=[];stats=Counter()
    for n in range(5,9):
        for k in range(3,8):
            for w in [[0,0]+[k+1]*(n-2),[0,0,1]+[k+1]*(n-3),
                      [0,0,1,1]+[k+1]*(n-4),[k+1]*(n-2)+[0,0],[0,0,1,k+1,k+1]+[1]*(n-5),
                      [0,0]+[1]*(n-2),[0,0,0]+[1]*(n-3),[1,1,2,0]+[3]*(n-4)]:
                answers,work=direct(k,w)
                stats['settings']+=work
                for mode,out in zip(modes,answers,strict=True):
                    group.append((k,mode,w,out))
    compare(tools,prior,group,stats)
    print('PASS extended controls',dict(stats),flush=True)
    k=4096
    cases=[(k,'advertised',[0,0]+[k+1]*(k-2),target),
           (k,'usable',[0,0,1]+[k+1]*(k-3),target),
           (k,'usable',list(range(1,k+1)),{0}),
           (k,'advertised',[0]*k,None),
           (k,'usable',[1]*k,None)]
    compare(tools,prior,cases,Counter())
    print('PASS maximum size and each submitted setting in the previous reader')

def reject(tools):
    bad=['','cover','cover 3 1 2','cover 18 bad 4','cover 3 usable','cover 3 usable 2,5',
         'audit 4 usable 1,1,2,0','cover 0 usable 0 trail','cover 02 advertised 1',
         'cover -1 usable 0','cover 4097 usable 0','cover 2 advertised 3,',
         'cover 3 advertised 00,1','cover 1 usable ０','cover 1 usable 2'+' '*65536,
         'cover 1 usable '+names([1]*4097),'cover 3 usable 18446744073709551616']
    for exe in tools:check(call(exe,bad)==['invalid']*len(bad),'invalid request')
    print('PASS',len(bad),'invalid requests per build')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        p=Path(td);tools=[build(p,i) for i in (0,3)];prior=build(p,3,'slots')
        reject(tools)
        small(tools,prior)
        templates(tools,prior)
