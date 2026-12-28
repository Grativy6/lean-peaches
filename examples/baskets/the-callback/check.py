"""Compare every possible invoice wire word with two Rust builds and direct counting."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from itertools import product,combinations
from verify import ROOT, require


def build(d, level):
    p = d / ('call'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'call.rs'),'-o',str(p)],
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
from itertools import permutations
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
def plan(p):return next(q for k in range(3) for q in panels(k) if good(p,q))
def tag(i):
    s=ORDERS[i]
    return str(2*int(s[-1]!=s[-2])+int(s[-2]!=s[-4]))
def direct(w):
    p=parents(w)
    if not p:return 'outside - - - -'
    q=plan(p)
    kind=['clean','repair','single' if len(p)==1 else 'ask'][dist(w,FULL[p[0]])]
    answers=','.join(value(i,q) for i in p)
    return f'{kind} {ids(p)} {q} {answers} '+''.join(tag(i) for i in p)

def solve(p,code):return len(set(code[i] for i in p))==len(p)
def choices():
    for w in words(8):
        p=parents(w)
        for q in ['-']+list('1234567')+[''.join(t) for t in permutations('1234567',2)]:
            for a in words(len(q)) if q!='-' else ['-']:
                yield f'lookup {w} {q} {a}',ids([i for i in p if value(i,q)==a])

def test(progs):
    def compare(tests):
        out=agree(progs,[q for q,_ in tests])
        for (q,v),w in zip(tests,out):require(v==w,(q,v,w))
        return len(out)
    require(len(HELD)==112 and len(set(HELD))==64,'held cells')
    require(Counter(map(len,HELD))=={1:32,2:48,3:32},'sizes')
    shapes=Counter(HELD)
    for k in range(1,9):
        for p in combinations(range(8),k):
            legal=k<4 and all(i+j!=7 for i,j in combinations(p,2))
            require(shapes[p]==(2**(3-k) if legal else 0),'incidence')
    t=compare([('read '+w,direct(w)) for w in words(8)])
    print('PASS 256 arrivals',Counter(direct(w).split()[0] for w in words(8)))
    query={q:sum(good(p,q) for p in HELD) for k in range(8) for q in panels(k)}
    t+=compare([('score '+q,str(n)) for q,n in query.items()])
    for k in range(8):print(k,'lines',dict(sorted(Counter(query[q] for q in panels(k)).items())))
    require([q for q in panels(3) if query[q]==112]==['124','127','147','247','356'],'faces')
    code=[''.join(row) for row in product('0123',repeat=8)]
    outcomes=[sum(m for p,m in shapes.items() if solve(p,z)) for z in code]
    t+=compare([('code '+z,str(n)) for z,n in zip(code,outcomes)])
    winners=[z for z,num in zip(code,outcomes) if num==112]
    require(set(winners)=={''.join(p+p[::-1]) for p in permutations('0123')},'four tags')
    print('PASS 65,536 fixed summaries and',len(winners),'perfect options including',''.join(map(tag,range(8))))
    t+=compare(list(choices()))
    # Exercise the longer reply path too, using every distinct ordered panel.
    u=0
    for k in range(3,8):
        items=[]
        for j,p in enumerate(permutations('1234567',k)):
            q=''.join(p); w=format((j*13)%256,'08b');a=value(j%8,q)
            items.append((f'lookup {w} {q} {a}',ids([i for i in parents(w) if value(i,q)==a])))
        u+=compare(items)
    print('PASS',t+u,'requests including 46,848 short lookups and',u,'long lookups.')
    for z in ['01101100','01101101','00111100','00000000']:print(z,'=>',direct(z))
    bad={'syntax':['','read','read  01101100','read 11111','read 01101100 ','read 0011011x','X','z'*257],
          'labels':['code -','code 1234','code 41230123','code 000000000'],
          'query':['score 22','score 9','score 8','score 007','score k','lookup 01101100 22 01'],
          'answer':['lookup 01101100 63 1','lookup 01101100 3 -','lookup 01101100 - 0','lookup 11111111 1 X']}
    for reason,qs in bad.items():compare([(q,reason) for q in qs])
    for p in progs:
        require(subprocess.check_output([p],input=b'\xff\nread 01101100\r\nscore 124',timeout=5)
          ==b'syntax\nask ACD 12 01,11,00 210\n112\n','stream')
    print('PASS',sum(map(len,bad.values())),'rejections plus stream framing.')
if __name__=='__main__':
    with TemporaryDirectory() as td:test([build(Path(td),level) for level in (0,3)])
