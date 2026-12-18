"""Try removing any of the thirteen chairs. Allow any new center, scale and orientations."""
import os,subprocess,tempfile
from pathlib import Path
from itertools import combinations
from functools import reduce
import verify as v
here=Path(__file__).resolve().parent
def prod(x,n):return tuple(n*a for a in x)
def scale(d,k):return v.mul(d,v.sc(k,-1))
def mask(rows):
    return reduce(int.__and__,rows,8191)
def cliques(a,k,ok):
    for i,x in enumerate(a):
        if len(a)-i<k:break
        if k==1:yield [x]
        else:
            for y in cliques([z for z in a[i+1:] if ok(x,z)],k-1,ok):yield [x]+y
def study(binary):
    words,m=v.words()
    empty=v.flip(m)
    words[empty].append(0)
    assert len(words)==6029 and all(len(q)==3 and all(len(x)==4 and x[3]==0 and max(map(abs,x))<=15 for x in q) for q in words)
    raw=''.join(' '.join(str(c) for x in q for c in x[:3])+'\n' for q in words)
    res=subprocess.run([binary],input=raw,capture_output=True,text=True,check=True)
    print(res.stderr.strip())
    lines=sorted([list(map(int,z.split())) for z in res.stdout.splitlines()])
    assert len(lines)==12
    survivors=[]
    complete=[]
    for line in lines:
        center=tuple(v.sc(*line[i:i+3]) for i in (0,3,6))
        d=tuple(line[9:13])
        pairs=[(x,v.minus(center,x))for x in words if v.minus(center,x) in words and x>v.minus(center,x)]
        use={v.minus(x,y):mask(words[x])|mask(words[y]) for x,y in pairs}
        assert len(use)==len(pairs)
        alive=set(range(13))
        sizes=[]
        for name,k,den,w,target in [('D',10,1,1,d),('I',6,5,6,scale(d,5)),('C',4,9,2,scale(d,3)),('O',3,0,3,scale(d,3))]:
            cand=[p for p in use if prod(v.dot(p,p),w)==target]
            if name=='D':assert len(cand)==line[-1]
            r=v.dot(cand[0],cand[0])
            def test(p,q):
                b=v.dot(p,q)
                if name=='O':return b==v.O
                sq=v.mul(b,b);rr=v.mul(r,r)
                if name=='D':return prod(sq,9) in [rr,prod(rr,5)]
                return prod(sq,den)==rr
            groups=list(cliques(cand,k,test))
            sizes.append(len(groups))
            if not groups:
                alive.clear()
                break
            required=mask([reduce(int.__or__,[use[t]for t in g],0)for g in groups])
            alive={i for i in alive if not required>>i&1}
        print('Offset x8',line[:9],'diameter² x16',d,'D/I/C/O cliques (stop on zero)',sizes,'removals',sorted(alive))
        if len(sizes)==4 and all(sizes):complete.append((center,d,sizes))
        if alive:survivors.append((line,alive))
    print('Surviving configurations with any one chair removed:',len(survivors))
    assert not survivors
    assert complete==[(v.Z,v.sc(288,96),[1,2,6,1])]

if __name__=='__main__':
    if not __debug__:raise ValueError('Use assertions')
    with tempfile.TemporaryDirectory(prefix='common-edge-') as temp:
        binary=Path(temp)/'centers'
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3',here/'exclusions'/'centers.cpp','-o',binary],check=True)
        study(binary)
