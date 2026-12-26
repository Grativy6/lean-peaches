"""Check each returned copy against actual full and reduced views under every small completion."""
from itertools import product,islice
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt):
    src=Path(__file__).resolve().parent/'rust/keep.rs'
    exe=d/f'reader{opt}'
    subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={opt}',src,
                    '-o',exe],check=True,timeout=45)
    print('keep.rs',sha256(src.read_bytes()).hexdigest(),'opt',opt,flush=True)
    return exe

def call(exe,lines):
    p=subprocess.run([exe],text=True,capture_output=True,input='\n'.join(lines)+'\n',
                     check=True,timeout=40)
    replies=p.stdout.splitlines()
    check(not p.stderr and len(replies)==len(lines),'reader protocol')
    return replies

from survey import partitions,possible,representatives
import re

def msg(t,rows,tags,keep=None):
    choice=('best' if keep is None else ','.join(str(i+1) for i in keep) or '-')
    data=[str(g+1)+':'+(''.join(str(row>>k&1) for k in range(t)) or '-') for g,row in zip(tags,rows,strict=True)]
    return ' '.join([str(t),choice]+data)

def ids(s):
    return [] if s=='-' else [int(x)-1 for x in s.split(',')]

def decode(answer):
    keep,reps,kind,*reason=answer.split()
    return ids(keep),ids(reps),kind,list(map(int,reason))

def validate(t,rows,tags,reply,requested):
    m=len(rows)
    kept,links,kind,reason=decode(reply)
    check(len(links)==m and len(set(kept))==len(kept) and set(kept)<=set(range(m)),'input map')
    covers=representatives(rows,tags)
    check(all(b in kept and covers[i]>>b&1 for i,b in enumerate(links)),'uncovered quote')
    check(all(i==j or not covers[i]>>j&1 for i in kept for j in kept),'redundant')
    choose=kept if requested is None else requested
    selected=sum(1<<i for i in choose)
    if kind=='gap':
        i,view,g=reason
        i-=1
        check(view==((1<<t)-1)^rows[i] and g==tags[i]+1,'wrong trace')
        fits=[x for x in range(m) if tags[x]+1==g and not rows[x]&view]
        check(i in fits and not (set(fits)&set(choose)),'counterexample fails')
    else:
        check(not reason and kind in ('smallest','extra') and all(v&selected for v in covers),'bad success')
        check((kind=='smallest')==(len(choose)==len(kept)),'price')
    return kept,kind

def run(exes):
    cases=files=gaps=0
    for m in range(5):
        for t in range(3):
            for tags in partitions(m):
                for h in (1,2) if t*m<=5 else (1,):
                    direct=[]
                    questions=[]
                    for rows in product(range(1<<t),repeat=m):
                        groups=possible(rows,tags,t,h)
                        scores=[mask for mask in range(1<<m) if all(r&mask for r in groups)]
                        opt=min(mask.bit_count() for mask in scores)
                        files+=1
                        for mask in range(1<<m):
                            picked=[k for k in range(m) if mask>>k&1]
                            questions.append(msg(t,rows,tags,picked))
                            want='gap' if mask not in scores else 'smallest' if len(picked)==opt else 'extra'
                            direct.append((rows,picked,want,opt))
                    cases+=len(questions)
                    a,b=(call(exe,questions) for exe in exes)
                    check(a==b,'two builds')
                    for (rows,picked,want,opt),report in zip(direct,a,strict=True):
                        keep,kind=validate(t,rows,tags,report,picked)
                        check(kind==want and len(keep)==opt,'different verdict')
                        gaps+=int(want=='gap')
    check(files==4864 and cases==73250,'small census')
    print('PASS',cases,'proposed copies across',files,'admission sets.',gaps,'failed with replayed witnesses.')

def edge(exes):
    issues=[]
    for t in range(18):
        for m in (1,5,17,64):
            for bands in (1,2,m):
                tags=[k%bands for k in range(m)]
                rows=[(1<<(k%t)) if t else 0 for k in range(m)]
                for keep in (None,[],list(range(m)),[0]):issues.append((t,rows,tags,keep))
    queries=[msg(*q) for q in issues]
    a,b=(call(exe,queries) for exe in exes)
    check(a==b,'stress')
    for (t,rows,tags,keep),reply in zip(issues,a,strict=True):
        validate(t,rows,tags,reply,keep)
    bad=['','2','-1 -','1 1','18 best','0 best 0:-','0 best 1:0','1 best 1:-','1 best 1:1:0',
         '1 0 1:1','1 1,1 1:1','1 2 1:1','1 best 65:0','1 best Ａ:1','1 best 1:０',
         '1 best '+'1:0 '*65,'1 01 1:0']
    for exe in exes:check(call(exe,bad)==['invalid']*len(bad),'syntax')
    print('PASS',len(queries),'additional copy checks up to 17 lines and 64 quotes,',len(bad),'invalid per build.')
    for line in ['2 best 1:10 1:01 1:11 1:10','2 2 1:10 1:01 1:11 1:10',
                 '2 1,2 1:10 1:01 1:11 2:10','2 best 1:10 2:01 3:11 4:10']:
        print(line,'=>',call(exes[0],[line])[0])

if __name__=='__main__':
    with TemporaryDirectory() as td:
        exes=[build(Path(td),opt) for opt in (0,3)]
        run(exes);edge(exes)
