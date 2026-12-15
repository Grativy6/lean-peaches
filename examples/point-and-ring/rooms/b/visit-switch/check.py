"""Read the actual two logs. Test original hit queries and every return
after each single loss, then exercise the merger on independent inputs.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
from visits import Line, answer, by_runs, changes, clocks_full, fixed, witness

def path(edges):
    # Follow the actual inequalities backwards and close by repeated joins.
    seen={(j,i) for i,j in edges}
    while True:
        more={(j,i) for j,h in seen for k,i in seen if h==k}
        if more<=seen:return seen
        seen|=more


def logs():
    line=Line(4)
    src=witness(4,3,1,True)
    assert src==((843,837,833),(843,845,841))
    assert by_runs(line,src[0],1,1)==by_runs(line,src[1],1,1)
    assert by_runs(line,src[0],1,2)!=by_runs(line,src[1],1,2)
    assert fixed(line,src[0],1,3)==fixed(line,src[1],1,3)
    diffs=Counter()
    ui=Counter()
    nominal=total=states=0
    for s in product(range(4),repeat=4):
        for skip in [None]+line.edges:
            returns=[]
            hits=[]
            for second,raw in enumerate(src):
                G={(0,1),(1,4),(2,4),(3,4)}
                if s[1]!=1:G.add((0,2))
                if s[2]!=2:G.add((0,3))
                if s[3]!=1 or second:G.add((0,4))
                G.discard(skip)
                returns.append(path(G))
                hits.append([any(all(up>>h&1 for h in range(i,j)) for i,j in G)
                             for up in range(16)])
                if skip in (None,(0,1)):
                    for offset,end in ((0,1),(14,4)):
                        assert answer(line,raw,s,1,line.bit.get(skip,0),shift=offset)==(
                            (end,0) in returns[-1])
            assert hits[0]==hits[1]
            nominal+=16
            assert returns[0]<=returns[1]
            gain=returns[1]-returns[0]
            if gain:
                assert gain=={(4,0)} and s[1:]==(1,2,1)
                assert skip in ((0,1),(1,4))
                diffs[changes(s)]+=1
            total+=1
            if skip in (None,(0,1)):
                states+=2
                if gain:ui[changes(s)]+=1
    assert diffs=={2:2,3:6} and ui=={2:1,3:3}
    print(nominal,"nominal comparisons equal")
    print(total,"return relations compared, changes needed",dict(diffs))
    print(states,"displayed settings, changes needed",dict(ui))


def mergers():
    rng=Random(513)
    n=0
    for length in (3,4,5):
        line=Line(length)
        def rand():
            return tuple(rng.randrange(1,line.names+1) for i in range(3))
        for j in range(90):
            A,B=rand(),rand()
            r=j%length
            k=(j//length)%3
            for view in (lambda A:fixed(line,A,k,r),
                         lambda A:by_runs(line,A,k,r,True),
                         lambda A:clocks_full(line,A)):
                u,v=view(A),view(B)
                merge=lambda a,b:tuple(x|y for x,y in zip(a,b))
                assert view(merge(u,v))==view(merge(A,B))
                n+=1
    print(n,"mergers agreed")


def files():
    here=Path(__file__).resolve().parent
    for p in sorted(here.iterdir()):
        if p.suffix in [".py",".lean",".cjs",".html",".rs"]:
            print(sha256(p.read_bytes()).hexdigest(),p.name)
    for f in ["scope-change/reader.py"]:
        print(sha256((here.parent/f).read_bytes()).hexdigest(),"../"+f)


if __name__=="__main__":
    logs()
    mergers()
    files()
