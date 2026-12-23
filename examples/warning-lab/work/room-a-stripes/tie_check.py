"""Solve the order-4 tie using the original weight only. The six
smaller arithmetic controls include other tie configurations. Check the
actual loss sites separately. Only --record creates a new file.
"""
from math import comb
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import sys,json,subprocess
import stride_check,repeat_check,prune,local

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=ROOT/'tie-check.json'
DISK=HERE/'disks.cpp'


def require(ok,why):
    if not ok:raise ArithmeticError(why)


def position(x):
    k=20+32*x
    u=1024*(1260*comb(k,10)+k-4)
    e=(u&-u).bit_length()-1
    require(k%32==20 and k%128 not in [14,27,46,91,110,123],'no first loss')
    require(e==stride_check.inspect(4,4,5,2*x+1)[-1],'original and factored orders')
    return k,e


def exact():
    rows=[]
    x=0
    for extra in range(129):
        a,b=x,x+(1<<extra)
        left,right=position(a),position(b)
        require(min(left[1],right[1])==19+extra and left[1]!=right[1],'next digit')
        if left[1]==19+extra:x=b;take=a;info=left
        else:x=a;take=b;info=right
        rows.append([extra,str(take),str(info[0]),info[1],str(x)])
    return rows


def permutation(m,b,j,bits):
    r=(b^j).bit_length()-1
    q=m-r+1
    values=[]
    for x in range(1<<bits):
        n=(2*x+1)<<m
        z=comb(n+b,b)*(-1)**j*comb(n-1,j)-1
        require(z%(1<<q)==0,'tie')
        values.append((z>>q)%(1<<bits))
    require(sorted(values)==list(range(1<<bits)),'permutation')
    return [m,b,j,bits,values.index(0),sha256(str(values).encode()).hexdigest()]


def calculate(exe):
    rows=exact()
    checks=[permutation(*d) for d in [(4,4,5,12),(4,5,4,9),(4,6,7,9),(5,8,10,9),(5,24,18,9),
                                       (6,16,20,9),(6,20,16,9)]]
    subprocess.run(['g++','-std=c++20','-O3',str(DISK),'-o',str(exe)],check=True,timeout=90)
    walks=[]
    for x in [int(r[1]) for r in rows[:14]]+[31]:
        k,e=position(x)
        full=repeat_check.walk(exe,k,k)[0]
        short=prune.run(k,110)
        require(k-short['distinct']==full[1] and short['losses']==sorted(full[4]),'traversals')
        walks.append([k,e,full[1],full[4],full[2],full[3],short['visited']])
    require(walks[2][:4]==[244,21,0,[]] and walks[-1][:4]==[1012,21,2,[[18,12,2]]],'same order')
    inputs=[Path(__file__),DISK,HERE/'stride_check.py',HERE/'repeat_check.py',HERE/'prune.py',
            HERE/'local.py',HERE/'TieDigits.lean',HERE/'NoStripeAtTen.lean']
    return dict(scope='129 prescribed orders, seven finite permutations, 15 complete counts with a pruning comparison.',
        columns=['extra','x','k','order','survivingX'],rows=rows,
        testColumns=['m','b','other','bits','zeroPosition','digest'],tests=checks,
        walkColumns=['k','order','missing','losses','visited','depth','pruned'],walks=walks,
        sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest() for f in inputs})


if __name__=='__main__':
    with TemporaryDirectory(prefix='tie-',dir=ROOT) as d:
        report=calculate(Path(d)/'walk')
    require(json.loads(json.dumps(report))==report,'format')
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:f.write(json.dumps(report,separators=(',',':'))+'\n')
    elif not sys.argv[1:]:require(json.loads(OUT.read_bytes())==report,'record changed')
    else:require(sys.argv[1:]==['--probe'],'usage')
    print(report['rows'][-1],sum(1<<t[3] for t in report['tests']),report['walks'][2],report['walks'][-1])
