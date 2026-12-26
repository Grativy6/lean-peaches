"""Measure what a viewer can infer from exact report strings, with and without a method label."""
from collections import defaultdict,Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from verify import ROOT,digest,require


def scan(n):
    answers=list(product(*[[i for i in range(n) if i!=x] for x in range(n)]))
    floors=Counter(min(Counter(row).values()) for row in answers)
    require(max(floors)==n//2,'fixed bound')
    print('fixed',n, 'functions',len(answers),'histogram',sorted(floors.items()))
    if n<=4:
        best=0
        for a,b in product(answers,repeat=2):
            possible=defaultdict(set)
            for method in (a,b):
                for origin,out in enumerate(method):possible[out].add(origin)
            best=max(best,min(map(len,possible.values())))
        require(best==n-1,'two method bound')
        print('unseen',n,'ordered pairs',len(answers)**2,'best',best)


def grid(lo,hi):
    return [(n,x,b) for n in range(lo,hi+1) for x in range(n) for b in range(2)]


def predictions(n,x,b):
    fixed=0 if x>=n//2 else n//2
    example=1-b if b==x else b
    return [f'{fixed} example.txt',f'{example} example.txt',f'{example} method-{"AB"[b]}.txt']


def native(rows):
    src=ROOT/'rust/presenter.rs'
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(src))
    bad=['fixed 0 0 0','hidden 1 0 0','file 4 4 1','fixed 3 0 2','hidden 3 0 -1',
         'offer 3 0 1','hidden 5 1','fixed 1025 2 1','file 3 2 1 extra','']
    commands=[]
    expected=[]
    modes=['fixed','hidden','file']
    for n,x,b in rows:
        commands.extend([f'{mode} {n} {x} {b}' for mode in modes])
        expected.extend(predictions(n,x,b))
    data='\n'.join(commands+bad)+'\n'
    with TemporaryDirectory() as td:
        exe=Path(td)/'presenter'
        for opt in (0,3):
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={opt}',
                            str(src),'-o',str(exe)],check=True,timeout=45)
            p=subprocess.run([exe],text=True,input=data,check=True,capture_output=True,timeout=45)
            lines=p.stdout.splitlines()
            require(not p.stderr and lines==expected+['invalid']*len(bad),'report mismatch')
            print('PASS Rust opt-level',opt,len(lines),'queries')
    views=defaultdict(lambda:defaultdict(set))
    for j,(n,x,b) in enumerate(rows):
        fixed,hidden,file=lines[3*j:3*j+3]
        require(hidden.split()[0]==file.split()[0],'different examples')
        for mode,record in zip(modes,(fixed,hidden,file)):
            require(int(record.split()[0])!=x,'actual shown')
            views[n,mode][record].add(x)
    for (n,mode),outputs in sorted(views.items()):
        lengths=sorted(map(len,outputs.values()))
        want={'fixed':[n//2,n-n//2],'hidden':[n-1,n-1],'file':[1,1,n-1,n-1]}
        require(lengths==want[mode],(n,mode,lengths))
        if n in (3,17):print(n,mode,'candidate sizes',lengths)
    print('PASS every visible string grouped by its exact bytes. Repeated possibilities count once.')


if __name__=='__main__':
    for i in range(2,7):scan(i)
    native(grid(2,128)+grid(1024,1024))
    print('CONTROL the same example ID with a method-specific filename has singleton cases.')
