"""Independent history enumeration, visibility tests and upper boundary checks."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from collections import Counter
from itertools import product,combinations
from verify import ROOT, require

MAX = (1 << 64)-1

def build(d, level):
    p = d / ('till'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'till.rs'),'-o',str(p)],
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

def tri(k):return k*(k+1)//2

def windows(k,t):
    w=tri(k)
    if t<w or t>2*w:return 'none'
    margin=min(t-w,2*w-t)
    return f'fit {int(margin>=k and (k!=4 or t==15))} {int(margin>=2*k-1)}'

def history(k):
    out={t:[] for t in range(tri(k),2*tri(k)+1)}
    for s in product('01',repeat=k):
        price=sum(i*(1+int(c)) for i,c in enumerate(reversed(s),1))
        out[price].append(''.join(s))
    return out

def buckets(paths,a,b):
    cells=[[] for _ in range(4)]
    for p in paths:cells[int(p[-a])+2*int(p[-b])].append(p)
    return cells

def mask(v):
    if not v:return '-'
    return ''.join(row[0] if len(set(row))==1 else '?' for row in zip(*v))

def literal(k):
    requests=[];expected=[];samples=total=0;first=0;balanced=Counter()
    for t,paths in history(k).items():
        one=all(len({p[-i] for p in paths})==2 for i in range(1,k+1))
        two=True
        for a,b in combinations(range(1,k+1),2):
            sets=buckets(paths,a,b)
            two=two and all(sets)
            if k==7 and t==42:balanced[tuple(sorted(map(len,sets)))]+=1
            queries=[f'pair {k} {t} {a} {b}']
            ans=[' '.join(f'{len(c)}:{mask(c)}' for c in sets)]
            total+=1
            if k<=8 or (a,b)==(1,k):
                for i,cell in enumerate(sets):
                    for index,word in enumerate(cell):
                        queries.append(f'pick {k} {t} {a} {b} {i} {index}')
                        ans.append(word)
                        samples+=1
                    queries.append(f'pick {k} {t} {a} {b} {i} {len(cell)}')
                    ans.append('no-path')
            requests.extend(queries);expected.extend(ans)
        req=f'test {k} {t}';price=f'fit {int(one)} {int(two)}'
        require(price==windows(k,t),('counterexample',k,t,price))
        requests.append(req);expected.append(price)
        first+=int(two)
    return requests,expected,total,samples,first,balanced

def unrestricted():
    for k in [2,3,4,5,6,7,8,9,10,17,35,120,1000,1<<32,(1<<53)+17,MAX]:
        w=tri(k)
        for d in [0,1,k-1,k,k+1,2*k-2,2*k-1,2*k,w//2]:
            for t in [w+d,2*w-d]:
                yield f'test {k} {t}',windows(k,t)
        yield f'test {k} {w-1}','none'
        yield f'test {k} {2*w+1}','none'

def independent(k,a,b):
    left=[w for w in range(1,k+1) if w!=a and w!=b]
    cache={}
    def counts(drop=0):
        if drop in cache:return cache[drop]
        d=Counter({0:1})
        for w in left:
            if w!=drop:d.update({x+w:y for x,y in list(d.items())})
        cache[drop]=d
        return d
    return counts

def wide(progs):
    k=120;maximum=tri(k);n=0
    for a,b in [(1,2),(1,120),(39,73),(119,120)]:
        sums=independent(k,a,b);all_counts=sums()
        for extra in [0,1,2,k,2*k-1,maximum//2,maximum-1,maximum]:
            t=maximum+extra
            pairs=agree(progs,[f'pair {k} {t} {a} {b}'])[0].split()
            for i,value in enumerate(pairs):
                f,pattern=value.split(':')
                r=extra-i%2*a-i//2*b
                count=all_counts[r]
                require(int(f)==count,'wide count')
                if not count:require(pattern=='-','impossible code');continue
                for j in [3,15,75,101,117]:
                    if j in (a,b):continue
                    start=sums(j)
                    exact='?' if start[r] and start[r-j] else ('0' if start[r] else '1')
                    require(pattern[-j]==exact,('wide marker',a,b,r,j))
                orders=sorted({0,count//2,count-1})
                found=agree(progs,[f'pick {k} {t} {a} {b} {i} {s}' for s in orders])
                require(found==sorted(set(found)),'wrong order')
                for w in found:
                    require(len(w)==k and set(w)<=set('01') and int(w[-a])+2*int(w[-b])==i,'bits')
                    require(sum(j*int(c) for j,c in enumerate(reversed(w),1))==extra,'price')
                    n+=1
    print('PASS 32 large two-line tables and',n,'large witnesses')
def test(progs):
    total=samples=hist=opens=0
    for k in range(2,14):
        req,exp,n,calls,both,dist=literal(k)
        got=agree(progs,req)
        require(len(got)==len(exp),'stream length')
        for a,b,line in zip(exp,got,req):require(a==b,('enumeration',line,a,b))
        total+=n;samples+=calls;hist+=2**k;opens+=both
        if k==7:
            print('42 patterns',dict(sorted(dist.items())))
            require(dist==Counter({(1,1,3,3):12,(2,2,2,2):9}),'pair census')
    print('PASS',hist,'histories,',total,'pair tables and',samples,'ranked paths for 2..13')
    print('PASS',opens,'bill and length pairs where every two-line pattern remains possible')
    tests=list(unrestricted())
    require(agree(progs,[q for q,a in tests])==[a for q,a in tests],'wide margin')
    print('PASS',len(tests),'boundary queries including the largest unsigned 64-bit k')
    wide(progs)
    bad={'shape':['test 1 1','pair 7 42 7 6','pair 7 42 0 2','pair 7 42 4 4','pair 7 42 1 8',
                   'pick 7 42 1 2 4 0','test 0 0'],
         'syntax':['','test 7 42 ','test -7 42','test 07 42','test 7 4.2','Test 7 42',
                   'test 7 ４２','test 7 42\x00','test 7\t42','test 7  42','x'*257],
         'outside':[f'test {MAX+1} 1',f'test 7 {2**128}','pair 121 10000 1 2','pick 121 10000 1 2 0 2'],
         'none':['pair 7 57 6 7','pair 7 27 1 2','pick 7 0 6 7 1 0'],
         'no-path':['pick 7 28 6 7 3 0',f'pick 7 42 6 7 0 {2**128-1}']}
    for cause,req in bad.items():
        for q,ans in zip(req,agree(progs,req)):require(cause==ans,(q,cause,ans))
    for p in progs:
        require(subprocess.check_output([p],input=b'test 7 \xff\ntest 7 42\r\npick 7 42 6 7 0 0',
            timeout=10)==b'syntax\nfit 1 1\n0011110\n','wire')
    print('PASS',sum(map(len,bad.values())),'negative controls plus framing')
if __name__=='__main__':
    with TemporaryDirectory() as td:test([build(Path(td),p) for p in (0,3)])
