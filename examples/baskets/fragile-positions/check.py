"""Reconstruct the error groups and compare invoices with two Rust builds and direct counting."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from itertools import product,combinations
from verify import ROOT, require


def build(d, level):
    p = d / ('weights'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'weights.rs'),'-o',str(p)],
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
UNIV=['12','14','124']
def width(q):return 0 if q=='-' else len(q)
def edit(x,p):return ''.join(str(1-int(c)) if a in p else c for a,c in zip(POSITION,x))
def short(p):
    if len(p)==1:return '-'
    if len(p)==3:return next(q for q in ('12','47') if good(p,q))
    # Choose the member of 1,2,4 whose predecessor in the cycle agrees.
    return next(q for q,b in zip('124','412') if good(p,q) and not good(p,b))

def partition():
    # Independently join pairs using intersections of their received words.
    require(set(PAIR)=={''.join(p) for p in combinations(POSITION,2)} and len(PAIR)==28,'pair labels')
    wires={p:{edit(x,p) for x in FULL} for p in PAIR}
    result=[]
    remaining=set(PAIR)
    while remaining:
        block={min(remaining,key=PAIR.index)}
        while True:
            cells=set.union(*(wires[p] for p in block))
            more={p for p in PAIR if wires[p]&cells}
            if more==block:break
            block=more
        require(len(block)==4 and len(cells)==16,'component dimensions')
        result.append((sorted(block,key=PAIR.index),sorted(cells)))
        remaining-=block
    return result
GROUPS=partition()
def design():
    plans={}
    for b,(block,cells) in enumerate(GROUPS,1):
        winning=[q for k in range(8) for q in panels(k) if all(good(parents(s),q) for s in cells)]
        fee=width(winning[0])
        q=next(t for t in UNIV if t in winning and width(t)==fee)
        for s in cells:
            require(s not in plans,'group overlap')
            plans[s]=(b,q)
    require(len(plans)==112,'arrivals')
    return plans
PLAN=design()
def view(s):
    if s not in PLAN:return 'outside'
    g,d=PLAN[s];p=parents(s)
    return f'{g} {ids(p)} {short(p)} {d}'
def event(pair,i):
    s=edit(FULL[i],pair)
    g,n,b,d=view(s).split()
    p=parents(s)
    for q in [b,d]:
        require([j for j in p if value(j,q)==value(i,q)]==[i],'reply')
    require(width(b)+1==len(p),'shortest')
    return f'{PAIR.index(pair)} {s} {g} {n} {b} {value(i,b)} {d} {value(i,d)}'
def csv(t):return ','.join(map(str,t))
def weigh(weights):
    tab=[];robust=[];bills=[]
    for x in FULL:
        visible=Counter();fixed=Counter()
        for p,n in zip(PAIR,weights,strict=True):
            s=edit(x,p)
            visible[short(parents(s))]+=n
            fixed[PLAN[s][1]]+=n
        bills.append(sum(width(q)*n for q,n in visible.items()))
        tab.append([visible[k] for k in BRIEF])
        robust.append([fixed[k] for k in UNIV])
    require(all(v==robust[0] for v in robust),'robustness')
    w=sum(weights);cost=sum(width(q)*n for q,n in fixed.items())
    require(cost==2*w+sum(weights[PAIR.index(p)] for t,(block,_) in enumerate(GROUPS,1)
            if t in (1,2,4,7) for p in block),'weighted cost')
    state='same' if all(v==tab[0] for v in tab) else 'different'
    return f'{w} {cost} {state} {csv(robust[0])} {csv(bills)} '+ ' '.join(map(csv,tab))

def profiles():
    for j in range(28):
        yield [int(e==j) for e in range(28)]
        yield [1+int(e==j) for e in range(28)]
    for m in (0,1,2,100,1000,(1<<36)-1):
        yield [(m<<28)+(1<<i) for i in range(28)]
    for idx in range(1,17):yield [1+(i*19+idx)**3 for i in range(28)]
    yield [1]*28
    yield [(1<<64)-1]*28

def test(progs):
    for i,(b,c) in enumerate(GROUPS,1):
        g,q=PLAN[c[0]]
        print('Group',g,' '.join(b),'minimum',width(q),'ask',q)
    tests=[('read '+s,view(s)) for s in words(8)]
    tests.extend(('event '+p+' '+k,event(p,i)) for p in PAIR for i,k in enumerate(IDS))
    profiles_list=list(profiles())
    for v in profiles_list:tests.append(('weigh '+csv(v),weigh(v)))
    for (line,t),out in zip(tests,agree(progs,[q for q,_ in tests]),strict=True):
        require(t==out,(line,t,out))
    print('PASS',len(tests),'requests, 256 arrivals, 224 labelled events and',len(profiles_list),'weight profiles.')
    for p in ['74','76']:
        w=[1+int(x==p) for x in PAIR]
        print('Double',p,weigh(w))
    v=[(100<<28)+(1<<e) for e in range(28)]
    require(max(v)*200<min(v)*201 and weigh(v).split()[2]=='different','spread')
    print('Offset 100',weigh(v))
    bad={'syntax':['','read','READ 11111111','event  76 A','read 0000000','read 1111111Ｋ','x'*601,'unknown'],
        'pair':['event '+s+' C' for s in ['36','K4','66','87','0K','7','321']],
        'order':['event 76 '+s for s in ['1','a','AA','I']],
        'number':['weigh '+csv(['1']*27+[s]) for s in ['+1','-1','01',str(1<<64),'2.1','']],
        'empty':['weigh '+csv([0]*28)],
        'count':['weigh '+csv([1]*j) for j in [1,27,29]]}
    bad['syntax'].append('weigh '+csv(['1']*27+[' ']))
    for why,ls in bad.items():
        for q,r in zip(ls,agree(progs,ls),strict=True):require(r==why,(q,r,why))
    for p in progs:
        require(subprocess.check_output([p],input=b'\xff\nread 00000000\r\nread 01101100',timeout=5)
           ==b'syntax\noutside\n2 ACD 12 124\n','stream framing')
    print('PASS',sum(map(len,bad.values())),'invalid requests and stream framing.')
if __name__=='__main__':
    with TemporaryDirectory() as td:test([build(Path(td),o) for o in (0,3)])
