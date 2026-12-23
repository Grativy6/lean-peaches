"""Count complete degree trees for translated finite patterns.
The Lean recurrence is independent of this table. Only --record writes a
new result. Use --probe to print without comparing or writing anything.
"""
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from subprocess import run
import sys,json
import prune,local

HERE=Path(__file__).resolve().parent
R=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=R/'repeat-check.json'
SOURCE=HERE/'disks.cpp'


def require(value,why):
    if not value:raise ArithmeticError(why)


def walk(program,lo,hi):
    p=run([str(program),str(lo),str(hi)],capture_output=True,text=True,check=True,timeout=90)
    rows=[[int(z) for z in line.split()] for line in p.stdout.splitlines()]
    require([w[0] for w in rows]==list(range(lo,hi+1)) and all(len(w)==6 for w in rows),'unfinished')
    drops=defaultdict(list)
    for line in p.stderr.splitlines():
        k,a,d,g,parent,left,right,*_=map(int,line.split())
        require(g==parent-left-right and g>=2 and lo<=k<=hi,'unbalanced')
        drops[k].append([a,d,g])
    for k,count,*_ in rows:
        require(count+sum(d[2] for d in drops[k])==k,'total')
    return [[k,k-count,visits,depth,drops[k]] for k,count,visits,depth,*_ in rows]


def build(program):
    run(['g++','-std=c++20','-O3',str(SOURCE),'-o',str(program)],check=True,timeout=90)
    previous=json.loads((R/'interval-check.json').read_bytes())
    old=[[int(z) for z in line.split()] for line in (R/'counts.txt').read_text().splitlines()]
    evidence={k:[k-c,v,d] for k,c,v,d,*_ in previous['data']+old}
    blocks=[]
    tests=0
    visits=0
    for lo,hi in [(6063,6106),(46,91)]:
        base=walk(program,lo,hi)
        require(all(z[1:4]==evidence[z[0]] for z in base),'baseline')
        shifted=[]
        for m in range(18):
            raw=walk(program,lo+(1<<m),hi+(1<<m))
            changed=[]
            for z,w in zip(base,raw):
                if z[1]!=w[1]:changed.append(z[0])
            shifted.append(dict(m=m,changed=changed,values=raw))
            visits+=sum(w[2] for w in raw)
            tests+=len(raw)
        blocks.append(dict(start=lo,stop=hi,base=base,shifts=shifted))
    parts=[]
    for m in range(15):
        group=[]
        for t in range(1,(1<<(m//3))+1):
            k=t<<m
            row=walk(program,k,k)[0]
            require(row[1]==0,('base zero test',k,row))
            group.append(row)
        parts.append(dict(m=m,values=group))
    checks=[]
    for b in [6094,78]:
        block=next(x for x in blocks if x['start']<=b<=x['stop'])
        for m in [7,11,12,13,14,15,16,17]:
            k=b+(1<<m)
            exact=block['shifts'][m]['values'][b-block['start']]
            short=prune.run(k,104)
            require(short['distinct']==k-exact[1] and short['losses']==sorted(exact[4]),('prune',k))
            checks.append([k,short['visited']])
    files=[Path(__file__),SOURCE,Path(prune.__file__),Path(local.__file__),R/'interval-check.json',R/'counts.txt']
    return dict(scope='Finite full disk counts. A repeated allowance in two different tests counts twice.',
        throughExponent=17,columns=['allowance','deficit','visits','maxDepth','drops'],translations=tests,
        visits=visits,blocks=blocks,zero=parts,pruning=checks,
        sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    with TemporaryDirectory(prefix='copies-',dir=R) as d:
        result=build(Path(d)/'count')
    require(json.loads(json.dumps(result))==result,'format')
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:f.write(json.dumps(result,separators=(',',':'))+'\n')
    elif not sys.argv[1:]:require(json.loads(OUT.read_bytes())==result,'record changed')
    else:require(sys.argv[1:]==['--probe'],'usage')
    for block in result['blocks']:
        print(block['start'],[(item['m'],item['changed']) for item in block['shifts']])
    print(result['translations'],result['visits'],sum(len(z['values']) for z in result['zero']),len(result['pruning']))
