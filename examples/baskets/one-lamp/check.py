"""Check bitwise mixtures directly, brute force the rule table and run the Rust reader."""
from itertools import product,combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from verify import require,ROOT,digest

def pack(row):
    return (sum(2**i for i,x in enumerate(row) if x==1),
            sum(2**i for i,x in enumerate(row) if x==2))

def light(row):
    return (len(row)-row.count(0))%2

def table(n):
    return list(product(range(3),repeat=n))

def enumerate_guards(n):
    rows=table(n)
    constraints=[]
    for i,j in combinations(range(len(rows)),2):
        a,b=rows[i],rows[j]
        if sum(u!=v for u,v in zip(a,b))!=1:continue
        ax,ay=pack(a)
        bx,by=pack(b)
        for xx,yy in product({ax,bx},{ay,by}):
            if xx & yy:continue
            k=next(k for k,z in enumerate(rows) if pack(z)==(xx,yy))
            if k not in (i,j):constraints.append((i,j,k))
    survivors=[]
    for rule in product((0,1),repeat=len(rows)):
        if all(rule[k] not in (rule[i],rule[j]) for i,j,k in constraints):
            survivors.append(''.join(map(str,rule)))
    require(survivors==[''.join(str(light(row)^start) for row in rows)
                        for start in (0,1)],'rule set')
    print('PASS',n,'keys,',2**len(rows),'one-bit rule tables. Survivors',*survivors)

def observe(n,old,spent,lamp):
    if not (0<=n<=31 and 0<=old<2**n and 0<=spent<2**n and lamp in (0,1)):
        return 'bad-input'
    total=0
    for _ in range(n):
        code=old%2+2*(spent%2)
        if code==3:return 'hold-cell'
        if code>0:total+=1
        old//=2
        spent//=2
    return 'consistent' if lamp==total%2 else 'hold-lamp'

def snapshots():
    for n in range(6):
        for a,b,t in product(range(2**n),range(2**n),range(2)):
            yield n,a,b,t
    for i in range(17):
        for a,b,t in product((0,1<<i),(0,1<<i),(0,1)):
            yield 17,a,b,t
    for i,j in combinations(range(17),2):
        mask=(1<<i)+(1<<j)
        for a,b in product((0,1<<i,1<<j,mask),repeat=2):
            yield 17,a,b,0
    yield from [(17,1<<17,0,0),(17,0,1<<17,0),(17,0,0,2),(32,0,0,0),(31,1<<30,0,1)]

def native(xs):
    src=ROOT/'rust/desk.rs'
    rows=[' '.join(map(str,row)) for row in xs]+['','bad','-1 0 0 1','17 1 0','0 0 0 0 0']
    expected=[observe(*row) for row in xs]+['bad-input']*5
    print('Rust source',digest(src))
    data='\n'.join(rows)+'\n'
    print(subprocess.check_output(['rustc','--version'],text=True).strip())
    with TemporaryDirectory() as td:
        binary=Path(td)/'read'
        for level in (0,3):
            subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={level}',
                            str(src),'-o',str(binary)],check=True,timeout=45)
            out=subprocess.run([binary],text=True,input=data,capture_output=True,
                               timeout=30,check=True)
            require(not out.stderr and out.stdout.splitlines()==expected,'Rust mismatch')
            print('PASS Rust opt-level',level,len(rows),'lines including repeats and bad inputs.')

def cases():
    # Hold every other key at zero. The probe sees no update log.
    for i in range(17):
        mask=1<<i
        endpoints=((mask,0,1),(0,mask,1))
        for x,y in product((0,mask),repeat=2):
            result=observe(17,x,y,1)
            require((result=='consistent')==((x,y,1) in endpoints),'one change')
    tags=[(17,0,0,light(tuple(1 if i==k else 0 for i in range(17)))) for k in range(17)]
    require(len(set(tags))==1 and observe(*tags[0])=='hold-lamp','ambiguity')
    print('PASS all 17 interrupted resets give the same rejected 00...0 plus lamp 1.')
    pairs=0
    for i,j in combinations(range(17),2):
        mask=2**i+2**j
        # old, spent and lamp. Clear both old flags, lose both new spent flags.
        require(all(observe(17,*s)=='consistent' for s in
                    [(mask,0,0),(0,mask,0),(0,0,0)]),'two changes')
        pairs+=1
    print('CONTROL all',pairs,'two-key changes admit the same false all-fresh image.')
    require(observe(17,0,0,0)=='consistent','undetectable endpoint')
    print('CONTROL a complete stale endpoint is consistent too.')

if __name__=='__main__':
    for n in range(3):enumerate_guards(n)
    native(list(snapshots()))
    cases()
