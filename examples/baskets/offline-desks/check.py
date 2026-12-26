"""Reconstruct the per-desk strips and enumerate prefix counts, one wording per run."""
from itertools import product,combinations
from collections import Counter,defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from verify import ROOT,require,digest


def strip(p,r,d):
    h=r//2
    if p==1:return list(range(r))
    low=list(range(d,p*h,p))
    middle=[h*p] if r%2 else []
    other=list(range((d+1)%p,p*h,p))[::-1]
    return low+middle+other


def price(p,r):
    return max(r,p*(r//2)+r%2) if p else 0


def build(p,r):
    positions={}
    for d in range(p):
        for j,mark in enumerate(strip(p,r,d),1):positions[d,j]=mark
    return positions


def inspect(p,r):
    pos=build(p,r)
    require(set(pos.values())==set(range(price(p,r))),'alphabet')
    lower=[(d,j) for j in range(1,r//2+1) for d in range(p)]
    if p and r%2:lower.append((0,1+r//2))
    if p==1:lower=list(pos)
    require(len(lower)==price(p,r),'lower certificate')
    for (d,i),(e,j) in combinations(lower,2):
        require(d==e or i+j<=r,'missing conflict')
    groups=defaultdict(list)
    for pair,m in pos.items():groups[m].append(pair)
    for points in groups.values():
        for (d,i),(e,j) in combinations(points,2):
            require(d!=e and i+j==r+1,'shared mark frontier')
    return pos


def allocations(p,limit,total):
    if not p:
        if total==0:yield ()
        return
    for i in range(min(limit,total)+1):
        for rest in allocations(p-1,limit,total-i):
            yield (i,)+rest


def issue(p,r,pos):
    for (d,j),m in pos.items():
        yield f'issue {p} {r} {d} {j}',str(m)


def scan(p,r,pos):
    outcomes=Counter()
    for total in range(r+2):
        for counts in allocations(p,r,total):
            labels=Counter(pos[d,j] for d,k in enumerate(counts) for j in range(1,k+1))
            repeated=[k for k,num in labels.items() if num>1]
            status='inside' if total<=r else 'outside'
            require(status=='outside' or not repeated,'in-range collision')
            outcomes[status,bool(repeated)]+=1
            key=' '.join(map(str,counts))
            dup=','.join(map(str,sorted(repeated))) or 'none'
            yield f'merge {p} {r} {key}',f'{status} {len(labels)} {dup}'
    if p==4 and r==9:
        require(outcomes=={('inside',False):715,('outside',False):260,('outside',True):22},outcomes)
        print('4 desks and cap 9, count vectors only',sorted(outcomes.items()))
    if p>=2 and r>=2:require(outcomes['outside',True]>0,'no overrun witness')


def native(rows):
    src=ROOT/'rust/branches.rs'
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(src))
    commands,answers=zip(*rows)
    data='\n'.join(commands)+'\n'
    with TemporaryDirectory() as td:
        exe=Path(td)/'branches'
        for level in [0,3]:
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={level}',
                            str(src),'-o',str(exe)],check=True,timeout=45)
            p=subprocess.run([exe],input=data,text=True,capture_output=True,check=True,timeout=45)
            require(not p.stderr and tuple(p.stdout.splitlines())==answers,'Rust mismatch')
            print('PASS Rust opt-level',level,len(answers),'requests')


if __name__=='__main__':
    rows=[]
    for p,r in product(range(13),range(18)):
        labels=inspect(p,r)
        rows.extend(issue(p,r,labels))
        if p<=5 and r<=9:rows.extend(scan(p,r,labels))
    print('PASS 234 layouts, 60 prefix inventories through cap+1, at most cap locally.')
    for d in range(4):rows.append((f'restart 4 9 {d}',f'lost-counter {d} {d}'))
    rows+= [(bad,'invalid') for bad in ['merge 4 9 10 0 0 0','merge 4 9 1','merge 65 1','issue 0 0 0 0',
                                      'issue 4 9 4 1','issue 4 9 1 0','issue 4 9 2 10','restart 1 0 0','']]
    native(rows)
    print('CONTROL a reset reproduces the original first mark on every desk even with two total issues.')
    print('CONTROL A9 and B1 reuse mark 1. A3,B3,C2,D2 are all distinct yet also exceed the cap.')
