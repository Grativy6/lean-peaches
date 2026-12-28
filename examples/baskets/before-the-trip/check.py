"""Compare every possible invoice wire word with two Rust builds and direct counting."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from itertools import product,combinations
from verify import ROOT, require


def build(d, level):
    p = d / ('trip'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'trip.rs'),'-o',str(p)],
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

MODES=('plain','before','after')
IDS='ABCDEFGH'
def words(n):return [''.join(w) for w in product('01',repeat=n)]
ORDERS=[s for s in words(7) if sum(i for i in range(1,8) if s[-i]=='1')==14]
def extra(x):return str(sum(int(x[-i]) for i in [3,5,6])%2)
FULL=[x+extra(x) for x in ORDERS]
def dist(x,y):
    require(len(x)==len(y),'width')
    return sum(a!=b for a,b in zip(x,y))
def scores(z,rows):return [dist(z,r) for r in rows]
def choose(data):
    near=[i+1 for i,d in enumerate(data) if d<=1]
    require(len(near)<=1,'two matching orders')
    return near[0] if near else 0
def digits(v):return ''.join(map(str,v))

def direct(mode,s):
    w=scores(s,FULL if mode=='before' else ORDERS)
    z=s+extra(s) if mode=='after' else s
    r=scores(z,ORDERS if mode=='plain' else FULL)
    return f'{choose(r)} {z} {digits(w)} {digits(r)}'

def walk(mode,i):
    clean=(FULL if mode=='before' else ORDERS)[i]
    result=[[0,0,0] for _ in range(len(clean)+1)]
    for z in words(len(clean)):
        ans=int(direct(mode,z).split()[0])
        result[dist(clean,z)][0 if ans==i+1 else 2 if ans else 1]+=1
    return ' '.join(csv(x) for x in result)

def csv(x):return ','.join(map(str,x))
def change(x,P):return ''.join(str(1-int(t)) if i in P else t for i,t in enumerate(x))
def nearby(rows):
    # Actual words with a clean or single-flip explanation.
    n=len(rows[0])
    return set(rows)|{change(x,[j]) for x in rows for j in range(n)}
def forced(rows,k):
    available=nearby(rows)
    return [sum(change(x,p) in available for p in combinations(range(len(x)),k)) for x in rows]
def gap(rows):
    return min(dist(x,y) for x,y in combinations(rows,2))
def extensions(col):
    rows=[x+c for x,c in zip(ORDERS,col)]
    return str(gap(rows))+' '+str(sum(forced(rows,2)))
def cut(rows,j):return [s[:j]+s[j+1:] for s in rows]
def drops(rows):
    d=gap(rows)
    require(d>=4,'bad catalogue')
    full=forced(rows,d-1)
    totals=list(zip(*(forced(cut(rows,j),d-2) for j in range(len(rows[0])))))
    for v,w in zip(totals,full):require(sum(v)==(d-1)*w,'average')
    return f'{d} {csv(full)} '+' '.join(csv(a) for a in totals)
def samples():
    def valid():
        yield FULL
        yield ['00000','11110']
        yield ['000000','111100','001111']
        for n in range(4,13):
            for d in range(4,n+1):
                yield ['0'*n,'1'*d+'0'*(n-d)]
        for n in [3,4,5,6,7]:
            for sub in combinations(FULL,n):yield list(sub)
        for start,n in [(13,8),(11,9),(17,10),(31,11),(19,12)]:
            a=[]
            for x in words(n)[start:]:
                if all(dist(x,y)>=4 for y in a):a.append(x)
                if len(a)==16:break
            yield a
    return list(dict.fromkeys(map(tuple,valid())))

def test(progs):
    tests=[]
    def add(q,v):tests.append((q,v))
    for m in MODES:
        for s in words(8 if m=='before' else 7):add('read '+m+' '+s,direct(m,s))
        for i,x in enumerate(IDS):
            a=walk(m,i)
            add(f'walk {m} {x}',a)
            if i==0:print(m,'correct,hold,wrong for k=0 upwards',a)
    columns=[]
    for z in words(8):
        x=extensions(z)
        if x=='4 0':columns.append(z)
        add('extend '+z,x)
    require(columns==['00010111','11101000'],'columns')
    cases=samples()
    for rs in cases:add('drops '+csv(rs),drops(rs))
    out=agree(progs,[q for q,_ in tests])
    for (q,v),w in zip(tests,out):require(v==w,(q,v,w))
    print('PASS',len(tests),'questions from two builds including 512 raw inputs, 24 complete fault sweeps, 256 assignments and',len(cases),'deletion experiments.')
    print('Every single flip correct and all 224 double flips held only for these columns',columns)
    show=['read plain 0110110','read before 01101100','read before 01101101','read after 0110110',
          'drops 00000,11110','drops 000000,111100,001111']
    for q in show:print(q,'=>',dict(tests)[q])
    # Exhaust the unaltered and corrupted packets on either qualifying assignment.
    for col in columns:
        rows=[s+b for s,b in zip(ORDERS,col)]
        for x in rows:
            for k in (0,1,2):
                for P in combinations(range(8),k):
                    z=change(x,P)
                    require(choose(scores(z,rows))==(0 if k==2 else rows.index(x)+1),'warning')
    bad={'syntax':['','X','read  plain 0110110','read plain 11111','read plain 0011112',
          'read before 0110110','read after 01101101','read plain １111111','read plain 1111111 ',
          'extend 11111','drops 0000,11111','drops aaaa,bbbb','walk A','x'*258],
         'mode':['read blank 0110110','walk later D'],'row':['walk plain I','walk before aa'],
         'size':['drops 000,111','drops 00000','drops '+','.join(words(5)[:17])],
         'distance':['drops 00000,00000','drops 00000,10111,10110']}
    for label,lines in bad.items():
        for q,r in zip(lines,agree(progs,lines)):require(label==r,(q,r,label))
    for p in progs:
        require(subprocess.check_output([p],input=b'\xff\nread plain 0110110\r\nread before 01101100',timeout=5)
          ==('syntax\n'+direct('plain','0110110')+'\n'+direct('before','01101100')+'\n').encode(),'stream')
    print('PASS',sum(map(len,bad.values())),'malformed inputs plus streaming boundaries')

if __name__=='__main__':
    with TemporaryDirectory() as tmp:test([build(Path(tmp),k) for k in (0,3)])
