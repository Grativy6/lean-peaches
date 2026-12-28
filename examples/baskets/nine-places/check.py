"""Independent enumeration of cost profiles and two-build tests of tangible policies."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from itertools import product,combinations
from verify import ROOT, require


def build(d, level):
    p = d / ('ask'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'placements.rs'),'-o',str(p)],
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

from collections import Counter

IDS='ABCDEFGH'
def words(n):return [''.join(w) for w in product('01',repeat=n)]
ORDERS=[s for s in words(7) if sum(i for i in range(1,8) if s[-i]=='1')==14]
def extra(x):return str(sum(int(x[-i]) for i in [3,5,6])%2)
FULL=[x+extra(x) for x in ORDERS]
def dist(x,y):
    require(len(x)==len(y),'width')
    return sum(a!=b for a,b in zip(x,y))
def parents(w):return tuple(i for i,x in enumerate(FULL) if dist(x,w)<=2)
def panel(w):
    p=parents(w)
    return p if p and dist(FULL[p[0]],w)==2 else ()
HELD=[p for s in words(8) if (p:=panel(s))]
def ids(p):return ''.join(IDS[j] for j in p) or '-'
def value(i,q):return ''.join(ORDERS[i][-int(a)] for a in q) if q!='-' else '-'
def good(p,q):return len(set(value(i,q) for i in p))==len(p)

POSITION='7654321K'
PAIR=["76","54","32","1K","75","64","31","2K","74","65","3K","21","73","62","51","4K","72","63","5K","41","71","6K","53","42","7K","61","52","43"]
KEY=['-','1','2','4','12','17','27','47','24','14']
def width(q):return 0 if q=='-' else len(q)
def edit(x,p):return ''.join(str(1-int(c)) if a in p else c for a,c in zip(POSITION,x))
def short(p):
    if len(p)==1:return '-'
    # Choose the member of 1,2,4 whose predecessor in the cycle agrees.
    return next(q for q,b in zip('124','412') if good(p,q) and not good(p,b))

DOUBLE={
    '12':'ABC ABD ACD BCD EFG EFH EGH FGH'.split(),
    '17':'ABE ACE ACG AEG BDF BDH BFH CEG DFH DGH'.split(),
    '27':'ABF ADF ADG AEF AFG BCE BCH BEF BEH CDG CDH CEH CGH DFG'.split()}
GROUP={s:p for s in words(8) if (p:=panel(s))}
SINGLES=[[e for e in PAIR if GROUP[edit(x,e)]==(i,)] for i,x in enumerate(FULL)]
EDGES=[s for s,p in GROUP.items() if len(p)==2 and set(p)<=set(range(1,7))]
# Combinations of words, not a recursion on the currently occupied vertices.
WAYS=[m for k in range(4) for m in combinations(EDGES,k) if
      len(set().union(*(GROUP[x] for x in m)))==2*k]
TEMPLATES={'27':DOUBLE,
    '17':{'17':'ABE ACE ACG AEF AEG BDF BDH BEF BFH CDG CDH CEG DFH DGH'.split(),
          '12':'ABD ABF ACD BCD CGH EFG EFH EGH'.split(),
          '24':'ABC ADF ADG AFG BCE BCH BEH CEH DFG FGH'.split()},
    '47':{'47':'ACG ADF ADG AEG AFG BCE BCH BDF BDH BEH BFH CEG CEH DFG'.split(),
          '12':'ABE ABF ACD AEF BEF CDG CDH CGH DGH EFH'.split(),
          '14':'ABC ABD ACE BCD DFH EFG EGH FGH'.split()}}
REV={q:{name:j for j,vs in table.items() for name in vs} for q,table in TEMPLATES.items()}

from functools import lru_cache
@lru_cache(maxsize=40)
def plan(n):
    require(1<=n<=856073,'range')
    if n<10:
        a,b=divmod(n-1,3)
        marks={edit(FULL[i],PAIR[t+1]):'27' for i,t in ((0,a),(7,b))}
        m=()
    else:
        k,v=divmod(n-10,4096)
        m=WAYS[k]
        q=next(q for q in TEMPLATES if all(good(GROUP[s],q) for s in m))
        marks={s:q for s in m}
        for i,x in enumerate(FULL):
            t=0 if i in (0,7) else (v//(4**(i-1)))%4
            marks[edit(x,SINGLES[i][t])]=next((short(GROUP[s]) for s in m if i in GROUP[s]),q)
    typ=q if n>=10 else '27'
    return {s:marks.get(s,REV[typ][ids(p)] if len(p)==3 else short(p)) for s,p in GROUP.items()}

def event(n,pair,i):
    s=edit(FULL[i],pair)
    q=plan(n)[s]
    require([j for j in GROUP[s] if value(j,q)==value(i,q)]==[i],'reply')
    return f'{PAIR.index(pair)} {s} {1+int(pair=="76")} {ids(GROUP[s])} {q} {value(i,q)}'
def ledger(n,i):
    calls=[plan(n)[edit(FULL[i],p)] for p in PAIR]
    freq=Counter(calls+calls[:1])
    a=sum(map(width,calls))
    return f"{a} {a+width(calls[0])} "+','.join(str(freq[k]) for k in KEY)

def controls():
    require(FULL==['00111100','01011010','01100110','01101001','10010110','10011001','10100101','11000011'],'codes')
    require(len(GROUP)==112 and Counter(map(len,GROUP.values()))=={1:32,2:48,3:32},'dimensions')
    require(all(len(x)==4 for x in SINGLES),'singles')
    require(Counter(ids(GROUP[s]) for s in EDGES)==
            {i+j:2 for i,j in combinations('BCDEFG',2) if i+j not in ['BG','CF','DE']},'edges')
    require(Counter(map(len,WAYS))=={0:1,1:24,2:120,3:64},'matchings')
    require(9+len(WAYS)*4**6==856073,'maps')
    for q,vs in REV.items():
        require(len(vs)==32 and sum(map(len,TEMPLATES[q].values()))==32,'table')
        require(all(good(p,vs[ids(p)]) for p in GROUP.values() if len(p)==3),'triple')
        print('Unseparated by',q,sorted({ids(GROUP[s]) for s in EDGES if not good(GROUP[s],q)}))
    print('PASS',len(EDGES),'shared deliveries and',len(WAYS),'matchings. Four private slots each for B to G.')
    # Count the local starting cost once for each physical row.
    for i in range(8):
        require(len([w for w,p in GROUP.items() if i in p])==28,'row')
        require(sum(len(p)-1 for p in GROUP.values() if i in p)==36,'local cost')
    for n in [1,10]:
        print('plan',n,'on A',ledger(n,0))

if __name__=='__main__':
    controls()
    with TemporaryDirectory() as td:
        progs=[build(Path(td),k) for k in (0,3)]
        trials=list(range(1,10))+[10+4096*k+(k*137%4096) for k in range(209)]+[856073]
        for n in trials:
            commands={f'read {n} {s}':f'{ids(GROUP[s])} {plan(n)[s]}' if s in GROUP else 'outside' for s in words(8)}
            for i,x in enumerate(IDS):
                commands[f'bill {n} {x}']=ledger(n,i)
                for p in PAIR:commands[f'event {n} {p} {x}']=event(n,p,i)
            replies=agree(progs,list(commands))
            require(replies==list(commands.values()),'policy '+str(n))
        print('PASS',len(trials),'plans x 488 queries in Python and Rust at opt levels 0 and 3.')
        bad={'event 0 76 B':'plan','event 1 67 C':'pair','bill 10 I':'order',
             'read 856074 01111000':'plan','read 9 123':'syntax','bill 09 A':'plan',
             'event 1 7k D':'pair','bill 1 Ä':'syntax','a'*1000:'syntax','':'syntax',
             'read 1 00000000':'outside','bill 1 A':ledger(1,0)}
        require(agree(progs,list(bad))==list(bad.values()),'parser')
        print('PASS malformed input, outside cases and recovery.')
        run=subprocess.run([progs[1],'--sweep'],capture_output=True,check=True,timeout=90)
        require(not run.stderr and run.stdout.split()==[str(i).encode() for i in (1,24,120,64,209,856073,856073*224)],'sweep')
        print('PASS optimized Rust. Distinct placements, separability, weighted privacy and prices on every row.')
        print('0/1/2/3 edges, matchings, maps, physical events',run.stdout.decode().strip())
