"""Make a dictionary of complete images, then try reassembling the two pieces."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from verify import require,digest,ROOT


def marks(kind,row):
    n=len(row)
    old=sum(2**i for i,x in enumerate(row) if x==1)
    if kind=='C':
        retained=[x for x in row if x!=1]
        high=sum(row)%2
    elif kind=='L':
        retained=row
        high=(n-row.count(0))%2
    else:raise ValueError(kind)
    payload=sum(2**i for i,x in enumerate(retained) if x==2)
    return old,high*2**n+payload


def key(row):
    return ''.join(map(str,row)) or '-'


def dictionary(kind,n):
    d={marks(kind,row):key(row) for row in product(range(3),repeat=n)}
    require(len(d)==3**n,'reused complete image')
    if kind=='C':
        colors={mark for _,mark in d}
        require(colors==set(range(2**n+(2**n//2))),'wrong range')
    return d


def mixtures(a,b):
    # Choose the source of every changed bit independently.
    delta=a^b
    subset=delta
    while True:
        yield a^subset
        if subset==0:break
        subset=(subset-1)&delta


def check_edits(kind,n,d):
    edits=failed=total=hidden=0
    example=None
    for x in product(range(3),repeat=n):
        f,g=marks(kind,x)
        for i,v in enumerate(x):
            if v==2:continue
            y=x[:i]+(v+1,)+x[i+1:]
            h,j=marks(kind,y)
            endpoints={key(x),key(y)}
            edits+=1
            for old,tag in product((f,h),(g,j)):
                require((old,tag) not in d or d[old,tag] in endpoints,'whole-record failure')
            bad=False
            for old,tag in product((f,h),mixtures(g,j)):
                total+=1
                if (old,tag) in d and d[old,tag] not in endpoints:
                    hidden+=1
                    bad=True
                    if example is None:example=(key(x),key(y),(old,tag),d[old,tag])
            failed+=bad
    if kind=='L':require(failed==0,'lamp failure')
    elif n:require(failed>0,'missing split control')
    if kind=='C' and n==1:require(example==('1','2',(0,0),'0'),example)
    print(kind,'n',n,'edits',edits,'whole failures 0','vulnerable edits',failed,
          'third images',hidden,'/',total,'first',example)


def native(lines):
    src=ROOT/'rust/desk.rs'
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),'source',digest(src))
    requests,expected=zip(*lines)
    data='\n'.join(requests)+'\n'
    with TemporaryDirectory() as td:
        exe=Path(td)/'desk'
        for level in [0,3]:
            subprocess.run(['rustc','-Dwarnings','-C',f'opt-level={level}','--edition=2021',
                            str(src),'-o',str(exe)],timeout=45,check=True)
            r=subprocess.run([exe],input=data,text=True,capture_output=True,timeout=45,check=True)
            require(not r.stderr and tuple(r.stdout.splitlines())==expected,'Rust decode mismatch')
            print('PASS Rust opt-level',level,len(requests),'inputs')


def readouts(kind,n,d):
    for old,tag in product(range(2**n),range(2**(n+1))):
        yield f'{kind} {n} {old} {tag}',d.get((old,tag),'hold')


if __name__=='__main__':
    lines=[]
    for n in range(8):
        for kind in 'CL':
            d=dictionary(kind,n)
            check_edits(kind,n,d)
            lines.extend(readouts(kind,n,d))
    k=17
    for kind in 'CL':
        for i in range(k):
            for val in range(3):
                row=tuple(val if i==j else 2 for j in range(k))
                x,y=marks(kind,row)
                lines.append((f'{kind} {k} {x} {y}',key(row)))
    for bad in ['C 18 0 0','L -1 0 0','C 1 2 0','C 0 0 1','X 2 1 2','L 1 0 4','C 1 2','C 0 0 0 0','']:
        lines.append((bad,'hold'))
    native(lines)
