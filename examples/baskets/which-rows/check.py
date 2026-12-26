"""Challenge the single-change test against actual competing whole policies."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import subprocess
from verify import ROOT,require,digest


def complete(n):
    row=[]
    def emit(x):
        if x==2**n:
            yield tuple(row)
            return
        for a in range(x.bit_count()+1):
            if all(v<=a+(y&~x).bit_count() and a<=v+(x&~y).bit_count()
                   for y,v in enumerate(row)):
                row.append(a)
                yield from emit(x+1)
                row.pop()
    return set(emit(0))


def edits(row,allrows):
    bits=[]
    for i,x in enumerate(row):
        other=lambda v:row[:i]+(v,)+row[i+1:] in allrows
        candidates=[v for v in range(i.bit_count()+1) if v!=x and other(v)]
        if candidates:
            require(len(candidates)==1 and abs(candidates[0]-x)==1,'step witness')
            bits.append('+' if candidates[0]>x else '-')
        else:bits.append('.')
    return ''.join(bits)


def marked(codes):
    return sum(1<<i for i,c in enumerate(codes) if c!='.')


def check_sets(n,rows):
    masks={x:marked(edits(x,rows)) for x in rows}
    covered=0
    for x,keep in masks.items():
        diffs=[sum(1<<i for i,(a,b) in enumerate(zip(x,y)) if a!=b) for y in rows if y!=x]
        require(all(keep&d for d in diffs),'changed several entries invisibly')
        require(all(1<<i in diffs for i in range(len(x)) if keep>>i&1),'fake witness')
        if n<=3:
            for subset in range(2**len(x)):
                require(all(subset&d for d in diffs)==(keep&subset==keep),'minimality')
                covered+=1
    print('PASS',n,'receipts',len(rows),'rules',len(rows)*(len(rows)-1),
          'ordered alternatives',covered,'all subset checks')


def text(row):
    return ''.join(map(str,row))


def native(testcases,highest):
    src=ROOT/'rust/select.rs'
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),'source',digest(src))
    data='\n'.join([t[0] for t in testcases]+['count '+str(i) for i in range(highest+1)])+'\n'
    profiles=[]
    with TemporaryDirectory() as td:
        for opt in [0,3]:
            binary=Path(td)/'select'
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={opt}',
                            str(src),'-o',str(binary)],timeout=60,check=True)
            p=subprocess.run([binary],text=True,input=data,capture_output=True,timeout=140,check=True)
            replies=p.stdout.splitlines()
            require(not p.stderr and replies[:len(testcases)]==[r for _,r in testcases],'bad selector')
            hist=[list(map(int,line.split(','))) for line in replies[len(testcases):]]
            require(len(hist)==highest+1,'count')
            profiles.append(hist)
            print('PASS Rust opt-level',opt,len(testcases),'editor cases')
    require(profiles[0]==profiles[1],'build disagreement')
    return profiles[0]


def cases(highest):
    result=[]
    counts=[]
    for n in range(highest+1):
        rows=complete(n)
        check_sets(n,rows)
        counts.append([0]*(2**n))
        for row in sorted(rows):
            code=edits(row,rows)
            result.append((text(row),code))
            counts[-1][marked(code).bit_count()]+=1
    return result,counts


if __name__=='__main__':
    small,h=cases(4)
    invalid=['1','02','010','0007','1x','count 6','', '0'*513]
    hist=native(small+[(v,'invalid') for v in invalid],5)
    require(hist[:5]==h,'different profile')
    require([sum(row) for row in hist]==[1,2,6,38,990,395094],'wrong totals')
    for n,f in enumerate(hist):print('n',n,'histogram from zero kept',f)
    require(hist[5][28:31]==[0,0,0] and hist[5][31]==2,'missing gap')
    print('GAP finite count only. On five receipts the largest sizes are 31 and 27.')
