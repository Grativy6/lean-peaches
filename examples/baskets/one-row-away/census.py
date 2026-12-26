"""Rebuild the old census and ask which policy labels have the same row manifest."""
from collections import Counter,defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import islice
from hashlib import sha256
import subprocess

def check(ok,why):
    if not ok: raise ValueError(why)

def policies(n):
    # Proper pinned three-colorings. Reconstruct grants only at complete colorings.
    lower=[[v^(1<<j) for j in range(n) if v>>j&1] for v in range(1<<n)]
    c=[0]*len(lower)
    def search(v):
        if v==len(c):
            row=[0]*len(c)
            for i in range(1,len(c)):
                k=lower[i][0]
                row[i]=row[k]+int((c[i]-c[k])%3==2)
            yield ''.join(map(str,row))
            return
        choices=7
        for j in lower[v]:choices&=~(1<<c[j])
        while choices:
            bit=choices&-choices
            c[v]=bit.bit_length()-1
            yield from search(v+1)
            choices^=bit
    yield from search(1)

def candidate(n,i,up):
    # 'up' means A gets one for the exceptional singleton.
    return ''.join(str((x.bit_count()+int(not up))//2+int(x==1<<i)*(1 if up else -1))
                   for x in range(1<<n))

def ask(reader,rows):
    p=subprocess.run([reader],text=True,input='\n'.join(rows)+'\n',check=True,
                     capture_output=True,timeout=90)
    check(not p.stderr and len(p.stdout.splitlines())==len(rows),'reply shape')
    return p.stdout.splitlines()

def compile_reader(d,file,level):
    src=Path(__file__).resolve().parent/'rust'/file
    exe=d/(src.stem+str(level))
    print(file,sha256(src.read_bytes()).hexdigest(),'opt',level,flush=True)
    subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={level}',
                    str(src),'-o',str(exe)],check=True,timeout=45)
    return exe

def census(reader,n):
    count=0
    highs=set()
    seconds=set()
    manifests=defaultdict(set)
    it=policies(n)
    while chunk:=list(islice(it,32768)):
        count+=len(chunk)
        for row,flags in zip(chunk,ask(reader,chunk)):
            check(flags!='invalid','non-policy')
            omissions=flags.count('.')
            if omissions==1:highs.add(row)
            if omissions==n:
                seconds.add(row)
                manifests[tuple(k for k,v in enumerate(flags) if v=='.')].add(row)
    check(count==[1,2,6,38,990,395094][n],'table census')
    guess=Counter(candidate(n,i,sign) for i in range(n) for sign in [False,True])
    check(seconds==set(guess),'unexpected runner')
    check(len(highs)==2 and all(any(sum(a!=b for a,b in zip(row,top))==1 for top in highs)
                                for row in seconds),'distance to top')
    check(all(len(group)==2 for group in manifests.values()),'ambiguous orientation')
    for omitted,group in manifests.items():
        if n>=3:
            common=(1<<n)-1
            for x in omitted[1:]:common&=x
            check(common.bit_count()==1,'index ambiguity')
            index=common.bit_length()-1
            check(group=={candidate(n,index,b) for b in (False,True)},'wrong pair')
        for bit in range(n):
            check({row[1<<bit] for row in group}=={'0','1'},'single query failure')
    print('n',n,'policies',count,'top',len(highs),'second',len(seconds),
          'distinct omissions',len(manifests),'policies per omission set',sorted(set(map(len,manifests.values()))),
          'representations per policy',sorted(set(guess.values())),flush=True)
    if n==5:
        for k in sorted(manifests):print(' ',k,'A on singleton 1:',sorted(row[1] for row in manifests[k]))

if __name__=='__main__':
    with TemporaryDirectory() as td:
        r=compile_reader(Path(td),'select.rs',3)
        for n in range(2,6):census(r,n)
