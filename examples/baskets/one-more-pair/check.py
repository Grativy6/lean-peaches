"""Cross-check actual Rust wires and every suggested alternative with a direct set oracle."""
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from itertools import product
from verify import ROOT,require,digest


def wire(n,a,b):
    key=f'{a:0{n}b}'
    high=key[0]
    prefix=''.join('0' if x==high else '1' for x in key[1:])
    left={i for i,x in enumerate(key) if x=='1'}
    right={i for i,x in enumerate(f'{b:0{n}b}') if x=='1'}
    clean=not (left & right)
    if '1' in prefix:
        return prefix+high+str(int(clean)),clean
    if not right:return prefix+'1',clean
    return prefix+'0'+str(int(clean)),clean


def grid(start,stop):
    return [(n,a,b) for n in range(start,stop+1) for a,b in product(range(2**n),repeat=2)]


def native(rows):
    malformed=['1 0','0 0 0','18 0 1','1 0 2','3 8 1','4 1 1 2','1 0 -1','']
    src=ROOT/'rust/choice.rs'
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(src))
    data=''.join(f'{n} {a} {b}\n' for n,a,b in rows)+'\n'.join(malformed)+'\n'
    expected=[wire(*q) for q in rows]
    with TemporaryDirectory() as td:
        exe=Path(td)/'choice'
        for level in [0,3]:
            subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={level}',
                            str(src),'-o',str(exe)],check=True,timeout=45)
            p=subprocess.run([exe],input=data,text=True,capture_output=True,timeout=50,check=True)
            lines=p.stdout.splitlines()
            require(not p.stderr and len(lines)==len(rows)+len(malformed),'count')
            require(lines[len(rows):]==['invalid']*len(malformed),'bad request')
            alone=total=0
            for (n,a,b),(bits,ok),line in zip(rows,expected,lines):
                got,tag,*rest=line.split()
                require(bits==got and tag==('clear' if ok else 'review'),'wrong verdict')
                if not ok:
                    require(not rest,'alt for conflict')
                elif (n,a,b)==(1,0,1):
                    require(rest==['alone'],'one-term exception')
                    alone+=1
                else:
                    c,d=map(int,rest)
                    require(0<=c<2**n and 0<=d<2**n and (c,d)!=(a,b),'bad candidate')
                    require(wire(n,c,d)==(bits,True),'wrong alternative')
                    total+=1
            print('PASS Rust opt-level',level,len(lines),'inputs,',total,'verified alternatives,',
                  alone,'single-term exception.')


def groups(n):
    D=defaultdict(list)
    for a,b in product(range(2**n),repeat=2):
        trace,ok=wire(n,a,b)
        require(ok==(a&b==0),'overlap')
        D[trace].append((a,b,ok))
    positives=[]
    for bits,hist in D.items():
        require(not any(bits[:j] in D for j in range(len(bits))),'early termination')
        require(len(set(v for a,b,v in hist))==1,'mixed decision')
        require(len(set(a for a,b,v in hist))*len(set(b for a,b,v in hist))==len(hist),'not rectangular')
        if hist[0][-1]:positives.append(len(hist))
    require(sum(positives)==3**n,'missing clear pair')
    require(min(positives)==(1 if n==1 else 2),'minimum')
    print(n,'terms,',len(D),'public paths,',len(positives),'clean. Smallest clear class',
          min(positives),'largest',max(positives))


if __name__=='__main__':
    for n in range(1,9):groups(n)
    large=2**17-1
    rows=grid(1,8)+[(17,i,large-i) for i in range(large+1)]
    rows.extend([(17,0,0),(17,1,1),(17,large,large)])
    native(rows)
    require(wire(2,3,0)==wire(2,0,0) and wire(2,0,3)==wire(2,0,1),'wrong exceptions')
    print('CONTROL a full supplier list forces the buyer empty. The other pair can keep that buyer.')
