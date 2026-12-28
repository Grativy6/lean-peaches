"""Read a proposed batch backwards. Check its required supports using literal set search."""
from math import comb
from itertools import combinations,product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='rows'):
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
def ask(m,d,rows=None):
    return ' '.join(map(str,['plan' if rows is None else 'audit',m,names(d),*(rows or [])]))

def minimal(m,d):
    # Any set hitting all the selected lines can be a row. Keep only the minimal ones.
    hits=[s for s in range(1<<m) if all(s&r for r in d)]
    return [s for s in hits if not any(t!=s and t&s==t for t in hits)]

def layout(m,d):
    if len(d)<2:return 'few'
    for i,r in enumerate(d):
        for j,h in enumerate(d):
            if i!=j and r&h==r:return f'redundant {i+1} {j+1}'
    u=0
    for h in d:u|=h
    for i,j in combinations(range(len(d)),2):
        if d[i]|d[j]!=u:return f'overlap {i+1} {j+1} {u^(d[i]|d[j])}'
    gaps=[s^u for s in d]
    common=u
    for h in d:common&=h
    return u,common,gaps

def plan(m,d):
    scope=layout(m,d)
    if type(scope) is str:return scope
    area,shared,gaps=scope;floor=comb(len(d),2)
    needed=minimal(m,d)
    q=shared.bit_count()+sum(a.bit_count()*b.bit_count() for a,b in combinations(gaps,2))
    check(q==len(needed)>=floor and (q==floor)==(area.bit_count()==len(d)),'required size')
    return dict(area=area,shared=shared,gaps=gaps,floor=floor,needed=needed)

def audit(m,d,rows,profile=None):
    p=profile or plan(m,d)
    if type(p) is str:return p
    projected=[s&p['area'] for s in rows]
    index=[projected.index(s)+1 if s in projected else 0 for s in p['needed']]
    missing=[s for i,s in zip(index,p['needed']) if i==0]
    bad=[i+1 for i,row in enumerate(rows) if not all(r&row for r in d)]
    outcome='both' if missing and bad else 'missing' if missing else 'conflict' if bad else 'fits'
    return dict(**p,index=index,missing=missing,conflict=bad,status=outcome)

def message(p):
    if type(p) is str:return p
    res='area %s shared %s gaps %s floor %s need %s rows %s'%(
        p['area'],p['shared'],names(p['gaps']),p['floor'],len(p['needed']),names(p['needed']))
    if 'status' not in p:return res
    return res+' %s index %s missing %s conflict %s'%(p['status'],names(p['index']),names(p['missing']),names(p['conflict']))

def confirm(f,msg):
    for tool in f:
        results=call(tool,[q for q,_ in msg])
        for (q,want),v in zip(msg,results,strict=True):check(v==want,(q,v,want))
    msg.clear()

def antichains(m):
    def visit(prefix,tail):
        yield prefix
        for i,r in enumerate(tail):yield from visit(prefix+[r],[s for s in tail[i+1:] if s&r!=r])
    return visit([],list(range(1<<m)))

def originals(m,rows):
    # Read every rule from scratch. Try every waiting set. Keep smallest
    # simultaneous failures by inclusion, without the pair-closure shortcut.
    rules=minimal(m,rows)
    failed={frozenset(r for r in rules if r&u==r) for u in range(1<<m)}
    joined=[a for a in failed if len(a)>=2]
    ins={a for a in joined if not any(b<a for b in joined)}
    return rules,ins

def same(m,d,rows,report):
    _,valid=originals(m,rows)
    ok=len(set(d))==len(d) and frozenset(d) in valid
    check(ok==(isinstance(report,dict) and report['status']=='fits'),(m,d,rows,report))

def small(tools,old):
    tests=[];earlier=[]
    stats=Counter()
    for m in range(5):
        options=list(antichains(m))
        books=[]
        for rows in options:
            lines,valid=originals(m,rows)
            books.append((rows,valid))
            request=' '.join(map(str,['find',m,(1<<len(lines))-1,*lines]))
            ids=[sum(1<<lines.index(x) for x in lot) for lot in valid]
            earlier.append((request,' '.join(map(str,sorted(ids,key=lambda x:(x.bit_count(),x)))) or '-'))
        for d in options:
            outline=plan(m,d)
            for rows,valid in books:
                r=audit(m,d,rows,outline)
                ok=frozenset(d) in valid
                check(ok==(isinstance(r,dict) and r['status']=='fits'),(m,d,rows,r))
                if type(r) is dict:stats[r['status']]+=1
                stats['comparison']+=1
                tests.append((ask(m,d,rows),message(r)))
                if len(tests)>4000:confirm(tools,tests)
        for k in range(5):
            for d in product(range(1<<m),repeat=k):
                stats['plan']+=1
                profile=plan(m,d)
                tests.append((ask(m,d),message(profile)))
                if type(profile) is str:stats[profile.split()[0]]+=1
                else:stats['feasible']+=1
                if len(tests)>4000:confirm(tools,tests)
    confirm(tools,tests)
    print('PASS subset enumeration and checklists',dict(stats),flush=True)
    total=len(earlier)
    confirm([old],earlier)
    print('PASS prior batch reader',total,'complete minimal families')

def large(tools):
    tests=[]
    for k in range(2,18):
        area=(1<<k)-1;d=[area^1<<i for i in range(k)]
        need=sorted(1<<i | 1<<j for i,j in combinations(range(k),2))
        p=dict(area=area,shared=0,gaps=[1<<i for i in range(k)],floor=comb(k,2),needed=need)
        tests.extend([(ask(k,d),message(p)),(ask(k,d,need),message(audit(k,d,need,p)))])
    # Every individual omission with 17 rivals. Include count-preserving defects.
    counts=Counter()
    for i,g in enumerate(need):
        for label,rows in [
             ('drop',need[:i]+need[i+1:]),
             ('copy',need[:i]+[need[i-1]]+need[i+1:]),
             ('widen',need[:i]+[area]+need[i+1:]),
             ('narrow',need[:i]+[g&-g]+need[i+1:]),
             ('duplicate',need+[g])]:
            r=audit(17,d,rows,p)
            check(r['missing']==([] if label=='duplicate' else [g]),'required pair')
            check(r['conflict']==([i+1] if label=='narrow' else []),'contradiction')
            tests.append((ask(17,d,rows),message(r)))
            counts[label]+=1
    for rows in (need+[1],need+[area]*(320-len(need)),need[::-1]):
        tests.append((ask(17,d,rows),message(audit(17,d,rows,p))))
    confirm(tools,tests)
    print('PASS every all-except-one design from 2 through 17, all 136 rows challenged',dict(counts),flush=True)

def example(tools,old):
    d=[15,23,25]
    rows=[33,10,44,18,52,24,42,63]
    full,valid=originals(6,rows)
    check(full==[15,23,25,42,50,56] and frozenset(d) in valid,'larger book')
    lines=['impact 6 7 '+' '.join(map(str,full))]
    reply=call(old,lines)[0]
    check(' first 7 waiting 31 ' in reply,'first interaction')
    print('PASS all six rules',full,reply)
    jobs=[]
    for batch in [d,d[::-1],[33,10,44],[3,3,5],[15],[1,2,4],[3,5,6]]:
        for src in [rows,rows[:4]+rows[5:],rows+[1,0],rows+[2],rows[::-1],rows+rows,[],[0]]:
            report=audit(6,batch,src)
            same(6,batch,src,report)
            jobs.append((ask(6,batch,src),message(report)))
    confirm(tools,jobs)
    print('PASS projection, duplicates, adverse rows and earlier classifier')

def reject(tools):
    bad=['','ask 1 1','audit','plan','plan 2','audit 18 -','audit 01 1','audit 1 -2',
         'plan 2 1,2 1','audit 2 1,,2','plan 2 01,2','audit 2 1,2 4','audit 2 4',
         'audit 0 1','plan -3 -','audit 1 1 ０','plan 1 1,-','plan 1 '+names([0]*64),
         'audit 2 - '+('1 '*321),'plan 2 2'+' '*8192,'audit 0 - 18446744073709551616']
    confirm(tools,[(q,'invalid') for q in bad])
    print('PASS',len(bad),'bad requests per build')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        p=Path(td);tools=[build(p,i) for i in (0,3)]
        old=build(p,3,'batches')
        reject(tools)
        example(tools,old)
        large(tools)
        small(tools,old)
