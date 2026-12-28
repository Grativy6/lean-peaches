"""Compare the frequency criterion, budget intervals and witnesses with every small setting."""
from itertools import product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='rare'):
    src=Path(__file__).resolve().parent/'rust'/(srcname+'.rs')
    exe=d/f'{srcname}{opt}'
    subprocess.run(['rustc','-Dwarnings','--edition=2021','-C','overflow-checks=yes','-C',f'opt-level={opt}',src,
                    '-o',exe],check=True,timeout=45)
    print(src.name,sha256(src.read_bytes()).hexdigest(),'opt',opt,flush=True)
    return exe

def call(exe,lines):
    if not lines:return []
    p=subprocess.run([exe],text=True,capture_output=True,input='\n'.join(lines)+'\n',
                     check=True,timeout=40)
    replies=p.stdout.splitlines()
    check(not p.stderr and len(replies)==len(lines),'reader protocol')
    return replies


def names(v):return ','.join(map(str,v)) or '-'



def ask(k,w):return f'profile {k} {names(w)}'
def request(k,z,p,a,w):return f'test {k} {z} {p} {a} {names(w)}'
def flags(xs):return ''.join(map(str,xs)) or '-'

def enumerate_settings(k,w):
    wanted=set(range(1,k+1))
    miss=len(wanted-set(w));bad=w.count(0)
    reached=set()
    pairs={2:set(),7:set()}
    cases=0
    for l in product(range(2),repeat=len(w)):
        lock=[x for i,x in zip(l,w) if i];free=len(w)-len(lock)
        gap=len(wanted-set(lock))
        for p,a in product(range(free+1),range(k+1)):
            z=(0 in lock)+2*(free+a<gap)+4*(p<bad)+8*(p+a<miss)
            reached.add(z)
            if z in pairs:pairs[z].add((p,a))
            cases+=1
    return reached,pairs,cases

def profile(k,w):
    freq=Counter(w)
    kinds=sorted((num,x) for x,num in freq.items() if 1<=x<=k)
    rare=kinds[0] if kinds else None
    b=freq[0];m=k-len(kinds)
    spare=len(w)-b-len(kinds)
    limits={}
    for code in [2,7]:
        low=(rare[0]+(b if code==2 else 0)) if rare else None
        high=min(m,len(w) if code==2 else max(b-1,0))
        limits[code]=[low,high] if low is not None and low<=high else None
    nine=bool(b and m>b and spare>=2)
    return dict(bad=b,missing=m,spare=spare,rare_id=rare[1] if rare else None,
           copies=rare[0] if rare else None,counts=[freq[j] for j in range(1,k+1)],
           two=limits[2],seven=limits[7],nine=nine,full=bool(nine and all(limits.values())))

def display(r):
    show=lambda x:'-' if not x else f'{x[0]}..{x[1]}'
    tag='-' if r['rare_id'] is None else '{rare_id}:{copies}'.format(**r)
    return ('bad {bad} missing {missing} spare {spare} rare '.format(**r)+tag+
         ' two '+show(r['two'])+' seven '+show(r['seven'])+
         f" nine {int(r['nine'])} full {int(r['full'])}")

def trial(k,w,profile,z,p,a):
    limits=profile['seven' if z==7 else 'two']
    if not limits:return dict(status='absent')
    m=profile['missing'];x=profile['rare_id']
    lo=max(limits[0],m-a)
    hi=min(limits[1],p)
    if lo>hi:return dict(status='over')
    free={i for i,v in enumerate(w) if v==x or (z==2 and v==0)}
    free.update(sorted(set(range(len(w)))-free)[:lo-len(free)])
    locks=[int(i not in free) for i in range(len(w))]
    return dict(status='fits',first=lo,last=hi,used_old=lo,used_new=m-lo,locks=locks)

def summary(r):
    if r['status']!='fits':return r['status']
    return 'fits {first}..{last} first {used_old} {used_new} '.format(**r)+flags(r['locks'])

def witness(k,w,z,v):
    if v['status']!='fits':return
    p,a,l=v['used_old'],v['used_new'],v['locks']
    need=set(range(1,k+1));held=[y for x,y in zip(l,w,strict=True) if x]
    free=len(w)-len(held)
    score=(0 in held)+2*(len(need-set(held))>free+a)+4*(p<w.count(0))+8*(len(need-set(w))>p+a)
    check(free==p and score==z and p+a==len(need-set(w)),'constructed witness')
    return f'audit {k} {p} {a} {names(w)} {flags(l)}',z

def check_file(k,w,work,prior,cover,stats,brute):
    reached,pairs,cases=enumerate_settings(k,w) if brute else (None,None,0)
    r=profile(k,w)
    requests=[(ask(k,w),display(r))]
    stats['files']+=1;stats['settings']+=cases
    if brute:
        check(r['full']==(len(reached)==15) and (9 in reached)==r['nine'],'coverage')
        for z,key in [(2,'two'),(7,'seven')]:
            limit=r[key]
            cheap={q for q,u in pairs[z] if q+u==r['missing']}
            check(cheap==(set(range(limit[0],limit[1]+1)) if limit else set()),'full interval')
    if len(w)<=7:
        cover.append((f'cover {k} usable {names(w)}',reached))
    configs=product([2,7],range(len(w)+1),range(k+1)) if brute else product([2,7],[0,len(w),4096],[0,k,4096])
    for z,p,a in configs:
        v=trial(k,w,r,z,p,a)
        if brute:
            actual={(q,u) for q,u in pairs[z] if q<=p and u<=a}
            if actual:
                x=min(i for i,j in actual if i+j==r['missing'])
                y=max(i for i,j in actual if i+j==r['missing'])
                check((v['status'],v['first'],v['last'])==('fits',x,y),'interval mismatch')
            else:check(v['status']==('over' if pairs[z] else 'absent'),'wrong obstruction')
        shot=witness(k,w,z,v)
        if shot:prior.append(shot);stats['witnesses']+=1
        requests.append((request(k,z,p,a,w),summary(v)))
        stats['queries']+=1
    work.extend(requests)

def flush(tools,old,panel,work,prior,cover):
    for exe in tools:
        for (q,want),got in zip(work,call(exe,[r[0] for r in work]),strict=True):
            check(want==got,(q,want,got))
    if prior:
        for (_,z),reply in zip(prior,call(old,[r[0] for r in prior]),strict=True):
            check(reply.startswith(f'score {z} '),'prior slot reader')
    if cover:
        for (_,expected),reply in zip(cover,call(panel,[r[0] for r in cover]),strict=True):
            actual={int(t.split(':')[0]) for t in reply.split()[1:]}
            check(expected==actual,'earlier diagnostic list')
    work.clear();prior.clear();cover.clear()


def sweep(tools,old,panel):
    stats=Counter();work=[];prior=[];cover=[]
    def check_one(k,w,brute=True):
        check_file(k,w,work,prior,cover,stats,brute)
        if len(work)>3500 or not brute:flush(tools,old,panel,work,prior,cover)
    for k in range(5):
        for n in range(5):
            for w in product(range(k+2),repeat=n):check_one(k,w)
    flush(tools,old,panel,work,prior,cover)
    print('PASS all ordered small files',dict(stats),flush=True)
    stats.clear()
    for k in range(2,9):
        for n in range(5,8):
            for w in ([0,0,1]+[k+1]*(n-3),[0,0,1,1]+[k+1]*(n-4),
                     [0,0,0,1,1]+[k+1]*(n-5),[0,2,2,0,1]+[0]*(n-5),
                     [0,0,1,2,1]+[k+1]*(n-5),[0,1]+[0]*(n-2)):
                check_one(k,w)
    flush(tools,old,panel,work,prior,cover)
    print('PASS larger comparison',dict(stats),flush=True)
    stats.clear()
    for w in [[0]*4096,[4097]*4096,[0,0,1]+[4097]*4093,list(range(1,4097)),[1]*4096]:
        check_one(4096,w,False)
    print('PASS maximum size controls',dict(stats))

def rejects(tools):
    cases=['','profile','profile 4','audit 1 -','profile 1 - 1','test 0 6 0 0 -','test 3 0 0 1 2',
      'test 1 2 -1 0 1','profile 4 01','profile -1 0','profile 0 2','profile 4097 1','profile 1 0,',
      'profile 0 ０','profile 1 18446744073709551616','profile 1 '+names([1]*4097),
      'test 1 7 4097 1 1','test 1 2 1 4097 2','profile 2 3'+' '*65536]
    for exe in tools:
        check(call(exe,[])==[] and call(exe,[''])==['invalid'],'empty batch and empty command differ')
        check(call(exe,cases)==['invalid']*len(cases),'input handling')
    print('PASS',len(cases),'invalid commands per build')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        p=Path(td);tools=[build(p,i) for i in (0,3)]
        rejects(tools)
        sweep(tools,build(p,3,'slots'),build(p,3,'cover'))
