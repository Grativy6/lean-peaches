"""Read the same tables with the earlier local editor and a square-witness reader."""
from collections import Counter
from itertools import islice
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from verify import require, digest, ROOT


def table(n,spot=None,mirror=False):
    return ''.join(str((k.bit_count()+int(mirror))//2+
                       ((-1 if mirror else 1) if k==spot else 0))
                   for k in range(1<<n))


def policies(n):
    """Enumerate all signed heights by choosing proper colors at each view."""
    size=1<<n
    neighbors=[[i^(1<<j) for j in range(n) if i>>j&1] for i in range(size)]
    coins=[0]*size
    grant=['0']*size
    def search(v):
        if v==size:
            yield ''.join(grant)
            return
        allowed=7
        for p in neighbors[v]:allowed &= ~(1<<coins[p])
        while allowed:
            c=(allowed&-allowed).bit_length()-1
            allowed &= allowed-1
            coins[v]=c
            p=neighbors[v][0]
            grant[v]=str(int(grant[p])+int((c-coins[p])%3==2))
            yield from search(v+1)
    yield from search(1)


def build(name,d,opt):
    src=ROOT/'rust'/(name+'.rs')
    if name=='select':
        require(digest(src)=='61df1422ea9f125ab145daf8d178431ca60de66b94b4a8d6b336bcd7b4ec1769',
                'previous editor drift')
    binary=d/(name+str(opt))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={opt}',
                    str(src),'-o',str(binary)],check=True,timeout=45)
    print('Rust',opt,name,digest(src))
    return binary


def answers(exe,rows):
    p=subprocess.run([exe],input='\n'.join(rows)+'\n',text=True,capture_output=True,
                     timeout=70,check=True)
    result=p.stdout.splitlines()
    require(not p.stderr and len(rows)==len(result),'bad reply')
    return result


def compare(rows,d,details):
    out=answers(d[1],rows)
    old=answers(d[0],rows)
    hist=Counter()
    for text,before,after in zip(rows,old,out):
        n=len(text).bit_length()-1
        fields=after.split()
        must=len(text)-before.count('.')
        require(fields[0]==str(must),'affected set differs')
        hist[must]+=1
        if fields[1]=='all':
            require(must==2**n-1 and before.startswith('.'),'missing omitted points')
        else:
            up,down=map(int,fields[1:3])
            pts=list(map(int,fields[3].split(',')))
            require(len(set(pts))==len(pts)==1+up*down>=n,'duplicated witness')
            require(up+down==n and min(up,down)>0,'directions')
            require(all(before[i]=='.' for i in pts),'claimed row is editable')
            root=pts[0]
            require(root>0 and all((v^root).bit_count()==2 for v in pts[1:]),'not a square')
            if details:
                h=[2*int(g)-i.bit_count() for i,g in enumerate(text)]
                want={root}
                for a in range(n):
                    for b in range(a):
                        if h[root^(1<<a)]!=h[root^(1<<b)]:
                            want.add(root^(1<<a)^(1<<b))
                require(set(pts)==want,'extra or missing opposite')
                require(all(h[v]==h[root] for v in pts),'wrong height')
        require(must==2**n-1 or must<=2**n-n,'forbidden size')
    return hist


if __name__=='__main__':
    print(subprocess.check_output(['rustc','--version'],text=True).strip())
    with TemporaryDirectory() as tmp:
        for opt in (0,3):
            readers=[build(f,Path(tmp),opt) for f in ('select','roof')]
            bad=['','1','010','00x1','09','0'*513]
            require(answers(readers[1],bad)==['invalid']*len(bad),'bad input')
            for n in range(6 if opt==3 else 5):
                hist=Counter()
                iterator=policies(n)
                while chunk:=list(islice(iterator,40000)):
                    hist.update(compare(chunk,readers,n<=4))
                require(sum(hist.values())==[1,2,6,38,990,395094][n],'coverage')
                if n>=2:
                    require(sorted(hist)[-2:]==[2**n-n,2**n-1],'ceiling')
                print('PASS build',opt,'n',n,'policies',sum(hist.values()),
                      'largest counts',sorted(hist.items())[-3:],flush=True)
            for n in range(2,10):
                rows=[table(n,None,m) for m in (False,True)]
                rows.extend(table(n,1<<i,m) for i in range(n) for m in (False,True))
                require(compare(rows,readers,True)=={2**n-1:2,2**n-n:2*n},'sharp examples')
            print('PASS both endpoint examples and each signed singleton variation, n=2..9.')
            example=table(5,1)
            print('Five receipts, one changed view',example,'->',answers(readers[1],[example])[0])
            print('CONTROL no root observation is essential, even though a root may have both slopes.')
