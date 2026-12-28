"""Check the optimized callback at every arrival with two Rust builds and direct counting."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from itertools import product,combinations
from verify import ROOT, require


def build(d, level):
    p = d / ('ask'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'ask.rs'),'-o',str(p)],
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
def panels(k):return [''.join(p) or '-' for p in combinations('1234567',k)]
def good(p,q):return len(set(value(i,q) for i in p))==len(p)

POSITION='7654321K'
PAIR=["76","54","32","1K","75","64","31","2K","74","65","3K","21","73","62","51","4K","72","63","5K","41","71","6K","53","42","7K","61","52","43"]
BRIEF=['-','1','2','4','12','47']
OPT=['-','1','2','4','12','17','27']
def width(q):return 0 if q=='-' else len(q)
def edit(x,p):return ''.join(str(1-int(c)) if a in p else c for a,c in zip(POSITION,x))
def short(p):
    if len(p)==1:return '-'
    if len(p)==3:return next(q for q in ('12','47') if good(p,q))
    # Choose the member of 1,2,4 whose predecessor in the cycle agrees.
    return next(q for q,b in zip('124','412') if good(p,q) and not good(p,b))

DOUBLE={
    '12':'ABC ABD ACD BCD EFG EFH EGH FGH'.split(),
    '17':'ABE ACE ACG AEG BDF BDH BFH CEG DFH DGH'.split(),
    '27':'ABF ADF ADG AEF AFG BCE BCH BEF BEH CDG CDH CEH CGH DFG'.split()}
def optimal(s,p):
    # Independent lookup from the selected exact cover, rather than Rust's tie breaker.
    if len(p)==3:
        choices=[q for q in DOUBLE if ids(p) in DOUBLE[q]]
        require(len(choices)==1,'cover')
        return choices[0]
    if len(p)==2:return short(p)
    return '27' if s in ('00001100','11110011') else '-'
def view(s):
    p=panel(s)
    if not p:return 'outside'
    return f'{ids(p)} {short(p)} {optimal(s,p)}'
def event(pair,i):
    s=edit(FULL[i],pair)
    n,b,d=view(s).split()
    p=parents(s)
    for q in [b,d]:
        require([j for j in p if value(j,q)==value(i,q)]==[i],'reply')
    require(width(b)+1==len(p),'shortest')
    return f'{PAIR.index(pair)} {s} {1+int(pair=="76")} {n} {b} {value(i,b)} {d} {value(i,d)}'
def csv(v):return ','.join(map(str,v))
def ledger(i,force=None):
    queries=[optimal(s,parents(s)) for p in PAIR for s in [edit(FULL[i],p)]]
    if force is not None:
        queries=[force.get(edit(FULL[i],p),q) for p,q in zip(PAIR,queries)]
    weighted=queries+[queries[0]]
    return sum(map(width,queries)),sum(map(width,weighted)),[weighted.count(q) for q in OPT]
def test(progs):
    tests=[('read '+s,view(s)) for s in words(8)]
    tests.extend(('event '+p+' '+k,event(p,i)) for p in PAIR for i,k in enumerate(IDS))
    for i,k in enumerate(IDS):
        b,w,h=ledger(i);require((b,w,h)==(38 if k in 'AH' else 36,38,[4,4,4,4,3,4,6]),k)
        tests.append(('bill '+k,f'{b} {w} '+csv(h)))
        print(k,'bill',b,'weighted numerator',w,'visible',csv(h))
    for (q,t),ans in zip(tests,agree(progs,[q for q,_ in tests]),strict=True):require(ans==t,(q,t,ans))
    require(len(set(PAIR))==28 and set(PAIR)==set(map(''.join,combinations(POSITION,2))),'error pairs')
    calls=[(s,short(panel(s)),optimal(s,panel(s))) for s in words(8) if panel(s)]
    require(len(calls)==112,'arrival count')
    print('PASS',len(tests),'valid requests, 256 arrivals, 224 events and 8 bills. Held arrivals',len(calls))
    changed=[s for s,b,d in calls if width(b)!=width(d)]
    require(changed==['00001100','11110011'],'extra requests')
    print('Different request lengths only on',changed,'Changed panel on',sum(b!=d for s,b,d in calls),'arrivals.')
    for s,b,d in calls:
        require(good(panel(s),d),'inconsistent request')
        if b==d:continue
        # Reverting one request need not spoil recovery. Check the frequency promise separately.
        if len({tuple(ledger(i,{s:b})[2]) for i in range(8)})==1:raise ValueError('undetected rollback '+s)
    print('PASS each single reversion to the old plan where the request differs breaks frequency equality.')
    bad={'syntax':['','read','READ 11111111','read  01101100','read 0011111','read 0011111Ｋ','z'*165,'extra'],
         'pair':['event '+p+' A' for p in ['67','77','K3','87','0K','7','45']],
         'order':['event 54 a','bill Z','bill 0','bill AA']}
    for why,ls in bad.items():
        for q,r in zip(ls,agree(progs,ls),strict=True):require(r==why,(q,r,why))
    for p in progs:
        require(subprocess.check_output([p],input=b'\xff\nread 00001100\r\nread 00000000',timeout=5)
          ==b'syntax\nA - 27\noutside\n','stream framing')
    print('PASS',sum(map(len,bad.values())),'invalid requests and framing.')
if __name__=='__main__':
    with TemporaryDirectory() as td:test([build(Path(td),o) for o in (0,3)])
