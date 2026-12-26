"""Compare a concrete tree with a separate search over possible public protocols."""
from pathlib import Path
from collections import defaultdict
from functools import lru_cache
from itertools import product
from tempfile import TemporaryDirectory
import subprocess,json
from verify import ROOT,digest,require

TREE=json.loads((ROOT/'common/tree.json').read_bytes())


def walk(a,b,t=TREE):
    bits=''
    while type(t) is list:
        who,group,zero,one=t
        require(who in ('A','B') and 0<group<255,'bad node')
        choice=a if who=='A' else b
        side=(group>>choice)&1
        bits+=str(1-side)
        t=zero if side else one
    require(type(t) is bool,'bad leaf')
    return bits,int(t)


def native():
    src=ROOT/'rust/tree.rs'
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(src))
    expect=[f'floor {i} {d}' for i,d in enumerate([4,4,6,99],1)]
    for a,b in product(range(8),repeat=2):
        trace,reply=walk(a,b)
        expect.append(f'{a} {b} {trace} {reply}')
    with TemporaryDirectory() as td:
        for opt in [0,3]:
            exe=Path(td)/'third'
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={opt}',
                            str(src),'-o',str(exe)],timeout=45,check=True)
            p=subprocess.run([exe],capture_output=True,text=True,check=True,timeout=45)
            require(not p.stderr and p.stdout.splitlines()==expect,'Rust divergence')
            print('PASS Rust opt-level',opt,'64 exchanges, 65,025 rectangles for each floor.')
            print('minimum depths for floors 1,2,3,4: 4 4 6 impossible')


def feasible(depth,goal):
    # Top-down yes/no decision. Rust instead minimizes depth bottom-up.
    sets=[tuple(i for i in range(8) if (v>>i)&1) for v in range(256)]
    clean=[sum(1<<j for j in range(8) if i&j==0) for i in range(8)]
    def split(s):
        i=(s-1)&s
        while i:
            if i<s-i:yield i
            i=(i-1)&s
    halves=[tuple(split(s)) for s in range(256)]
    @lru_cache(None)
    def go(r,c,d):
        if r>c:return go(c,r,d)
        ok=sum((clean[a]&c).bit_count() for a in sets[r])
        if ok==0:return True
        if ok<goal:return False
        if ok==len(sets[r])*len(sets[c]):return True
        if not d:return False
        for p in halves[r]:
            if go(p,c,d-1) and go(r-p,c,d-1):return True
        for p in halves[c]:
            if go(r,p,d-1) and go(r,c-p,d-1):return True
        return False
    result=go(255,255,depth)
    states=go.cache_info().currsize
    go.cache_clear()
    print('depth',depth,'floor',goal,'attainable',result,'memoized states',states)
    return result


def groups():
    clean=defaultdict(list)
    all_paths=defaultdict(list)
    for a,b in product(range(8),repeat=2):
        t,r=walk(a,b)
        require((r==1)==(a&b==0) and len(t)<=6,'incorrect answer')
        all_paths[t].append((a,b,r))
        if r:clean[t].append((a,b))
    for t,L in all_paths.items():
        require(all(t[:i] not in all_paths for i in range(len(t))),'path extends a leaf')
        require(len(set(r for a,b,r in L))==1,'mixed output')
        require(len({a for a,b,r in L})*len({b for a,b,r in L})==len(L),'bad rectangle')
    require(len(clean)==8 and sum(map(len,clean.values()))==27,'coverage')
    require(min(map(len,clean.values()))==3,'claimed floor')
    require(len({walk(x,7-x)[0] for x in range(8)})==8,'complementary inputs')
    for t,cases in sorted(clean.items()):print('clear',t,'size',len(cases),cases)
    print('PASS',len(all_paths),'total leaves.',len(clean),'clear.',len(all_paths)-len(clean),'conflict.')
    print('CONTROL 4 choices on all 8 complementary transcripts would require 32 clear pairs. Only 27 exist.')
    return clean


if __name__=='__main__':
    groups()
    require(not feasible(5,3) and feasible(6,3),'depth cutoff')
    native()
