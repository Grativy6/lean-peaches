"""Check complete rosters, all small reply vectors, bounds, and compressed witnesses."""
from functools import lru_cache
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from collections import Counter
from math import isqrt
from itertools import product
from verify import ROOT, require

MAX = (1 << 64)-1

def build(d, level):
    p = d / ('receipt'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'receipt.rs'),'-o',str(p)],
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

def tri(n):return n*(n+1)//2
def roots(cap):
    # Integer second-order recurrences, separately checked by a discriminant scan.
    p,c,d=1,6,8
    while True:
        require(c*c==tri(d),'equation')
        if 2*c*c>cap:
            return
        yield c,d
        p,c=c,6*c-p
        d=(isqrt(1+8*c*c)-1)//2

def lines(cap):
    pairs=list(roots(cap))
    return [(c,d,cap//(2*c*c)) for c,d in pairs[::-1]]

def measure(cap):
    bands=lines(cap)
    count=sum(k for _,_,k in bands)
    w=sum(tri(k) for _,_,k in bands)
    first=6 if not bands else 6*bands[0][0]-(bands[1][0] if len(bands)>1 else 1)
    second=(isqrt(1+8*first*first)-1)//2
    require(2*first*first>cap,'premature stop')
    return count,w,first,second,bands

def exact(cap):
    n,w,c,d,bands=measure(cap)
    text=';'.join(f'{p},{q},{k}' for p,q,k in bands) or '-'
    return f'invoice {n} {w} {2*w} {w.bit_length()} {c} {d} {text}'

def weights(cap):return [x for _,_,k in lines(cap) for x in range(k,0,-1)]
def by_height(n):
    # Direct test of both arithmetic menus from the two recorded heights.
    for h in range(1,n+1):
        for j in range(h):
            gap=h-j
            if gap%2!=0 or h%gap!=0:continue
            q=h//gap
            if q>1 and isqrt(q)**2==q and isqrt(8*q+1)**2==8*q+1:
                yield h,j,gap//2

def roster(b):
    return [(n*2*c*c,n*2*(c*c-1),n) for c,d,k in lines(b) for n in range(k,0,-1)]
def line(i,h,j,n):return f'row {i} {h} {j} {n} {2*n}'
def pay(ws):
    counts=Counter({sum(ws):1})
    for w in ws:
        counts.update({k+w:v for k,v in list(counts.items())})
    return counts

def witness(cap,x,out):
    k,w,_,_,bands=measure(cap)
    if x<w or x>2*w:
        require(out=='none','accepted impossible total')
        return None
    head,actual,pieces=out.split(' ')
    require(head=='witness' and int(actual)==x,'wrong target')
    rows=[] if pieces=='-' else [tuple(map(int,p.split(','))) for p in pieces.split(';')]
    require(len(rows)==len(bands),'rate count')
    total=w
    for (_,_,m),(p,q) in zip(bands,rows):
        require(0<=p<=m and (q==0 or 0<q<m-p),'coupon limits')
        total+=p*(2*m-p+1)//2+q
    require(total==x,'wrong sum')
    return rows
def words(cap,rows):
    return ''.join('1' if n>m-p or n==q else '0' for (_,_,m),(p,q) in zip(lines(cap),rows)
                   for n in range(m,0,-1)) or '-'

def check(progs):
    for c in range(2,10**6+1):
        if isqrt(8*c*c+1)**2==8*c*c+1:
            require((c,(isqrt(8*c*c+1)-1)//2) in set(roots(2*10**12)),'skipped root')
    pairs=list(by_height(2500))
    require(sorted(pairs)==sorted(roster(2500)) and len(set(pairs))==len(pairs),'height census')
    calls=list(range(2501))+[72*k*k for k in range(1,150)]+[10**12,1<<53,MAX]
    for c,d in roots(MAX):
        for n in [2*c*c-1,2*c*c,2*c*c+1]:calls.append(n)
    for cap,out in zip(calls,agree(progs,[f'invoice {n}' for n in calls])):
        require(out==exact(cap),(cap,out,exact(cap)))
        if cap<=2500:
            require(sum(h<=cap for h,j,n in pairs)==measure(cap)[0],'prefix')
    print('PASS',len(calls),'invoices including 0 through 2500, all family boundaries and u64 max')
    print('PASS square indices 2 through a million and all',tri(2500),'ordered positive-height reports at cap 2500')
    lookups=[];expected=[]
    for cap in [0,71,72,512,1225,2449,2450,2500,83232,100000]:
        for i,(h,j,n) in enumerate(roster(cap),1):
            lookups.extend([f'row {cap} {i}',f'find {cap} {h} {j}'])
            expected.extend([line(i,h,j,n)]*2)
    require(agree(progs,lookups)==expected,'ledger lookup')
    q,_,_,_,bands=measure(MAX)
    i=0
    for c,d,k in bands:
        for n in sorted(set([k,k//2,1])):
            h=n*2*c*c;j=h-2*n;index=i+k-n+1
            require(agree(progs,[f'row {MAX} {index}',f'find {MAX} {h} {j}'])==[line(index,h,j,n)]*2,'large address')
        i+=k
    require(i==q,'top size')
    print('PASS',len(lookups),'bidirectional lookups, plus first, middle and final weights in each large block')
    entries=flips=0
    for cap in [0,72,144,216,288,360,432,504,512,576,648,720,792,864,936]:
        ws=weights(cap);k=len(ws)
        rows=[''.join(bits) or '-' for bits in product('01',repeat=k)]
        totals=[int(z.split()[1]) for z in agree(progs,[f'charge {cap} {s}' for s in rows])]
        require(len(set(rows))==1<<k and Counter(totals)==pay(ws),'all assignment counts')
        entries+=len(rows)
        for idx,total in enumerate(totals):
            for j,cost in enumerate(ws):
                other=idx^(1<<(k-1-j))
                require(abs(total-totals[other])==cost,'unpaid flip')
                flips+=1
        if cap==512:
            print('42',','.join(bits for bits,total in zip(rows,totals) if total==42))
    print('PASS',entries,'explicit histories and',flips,'one-line changes')
    tally=0
    for cap in [0,71,72,144,512,1225,2449,2450,5000]:
        ws=weights(cap)
        counts=pay(ws)
        require(set(counts)==set(range(sum(ws),2*sum(ws)+1)) and sum(counts.values())==2**len(ws),'gaps')
        choices=list(range(max(0,sum(ws)-1),2*sum(ws)+2))
        ways=agree(progs,[f'ways {cap} {x}' for x in choices])
        built=agree(progs,[f'witness {cap} {x}' for x in choices])
        bills=[];res=[]
        for x,a,y in zip(choices,ways,built):
            require(a==f'ways {counts[x]}',('multiplicity',cap,x,a))
            p=witness(cap,x,y)
            if p is not None:
                bills.append(f'charge {cap} {words(cap,p)}')
                res.append(f'total {x}')
        require(agree(progs,bills)==res,'witness replay')
        tally+=len(res)
    print('PASS',tally,'possible totals with exact multiplicities, witnesses and independent recomputation')
    for cap in [8000,10**6,10**12,MAX]:
        size,w,*_=measure(cap)
        choices=[w-1,w,w+1,w+w//2,2*w-1,2*w,2*w+1]
        for x,a in zip(choices,agree(progs,[f'witness {cap} {x}' for x in choices])):
            witness(cap,x,a)
    bad={'outside':[f'invoice {MAX+1}',f'ways 512 {2**128}','charge 100000 1','ways 10000 13000'],
         'syntax':['','invoice','invoice 00','invoice 2.5','invoice +2','invoice ２','invoice  72',
                   'invoice 72 ','find 512 -1 0','invoice 0\t','witness 8 0\x00','x'*2049],
         'no-row':['row 0 1','row 512 0','row 512 8','find 512 72 0','find 512 72 71',
                   'find 512 71 72','find 512 720 700','find 20 1 1',f'find 0 {2**128-1} 1'],
         'wrong-replies':['charge 0 1','charge 512 -','charge 512 1102001','charge 512 000001']}
    for error,items in bad.items():
        for a,b in zip(items,agree(progs,items)):require(b==error,(a,b,error))
    for p in progs:
        require(subprocess.check_output([p],input=b'invoice \xff\nways 512 42\r\ncharge 512 1100001',
            timeout=5)==b'syntax\nways 8\ntotal 42\n','framing')
    print('PASS wide witnesses,',sum(map(len,bad.values())),'negative controls and stream boundaries')
    print('Widest',exact(MAX))
if __name__=='__main__':
    with TemporaryDirectory() as td:check([build(Path(td),level) for level in (0,3)])
