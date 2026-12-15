"""Independent relation oracle and exact decoding without access to raw choices."""
from pathlib import Path
from collections import Counter
from itertools import combinations
from random import Random
import sys
from lines import compact,blocks,best_compact

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'visit-switch'))
import visits


def rows(n,log,word):
    assert len(word)==n-1
    edges=[[]for _ in range(n)]
    for (i,j),w in log.items():
        if w and w!=word[j-1]:edges[i].append(j)
    return edges


def closure(edges,skip=()):
    # Each bit is a destination. Scan the time line backwards.
    dst=[1<<i for i in range(len(edges))]
    for i in reversed(range(len(edges))):
        for j in edges[i]:
            if (i,j) not in skip:dst[i]|=dst[j]
    return dst


def old(f):
    # A missing fixed edge may be the only useful deletion. It suffices
    # to remove the maximum number of active fixed edges and demand a
    # replacement for EVERY variable edge that could be active.
    count=0
    for name in f.active:
        G=rows(f.N,f.fixed,(name,)*(f.N-1))
        present=[(i,j)for i,row in enumerate(G)for j in row]
        need=[0]*f.N
        for (i,j),values in f.slots.items():
            if any(w and w!=name for w in values):need[i]|=1<<j
        for D in combinations(present,min(len(present),f.g-1)):
            got=closure(G,D)
            assert all(not target&~mask for target,mask in zip(need,got))
            count+=1
    return count


def make_oracle(f,actual):
    cache={}
    def oracle(i,j,word):
        if word not in cache:cache[word]=closure(rows(f.N,actual,word))
        return bool(cache[word][i]&(1<<j))
    return oracle


def check(f,reps=0,micro=False):
    universe=f.levels()
    counts=Counter(map(len,f.slots.values()))
    unique=old(f)
    cases=range(universe) if micro else range(reps)
    rng=Random(13)
    line=visits.Line(f.N-1)
    tests=trials=direct=0
    for rep in cases:
        if micro:
            actual=f.load(rep)
        elif rep<=f.m+1:
            actual=f.fixed|{e:v[rep%len(v)]for e,v in f.slots.items()}
        else:
            actual=f.load(rng.randrange(universe))
        target=f.rank(actual)
        assert f.load(target)==actual
        if micro:assert target==rep
        oracle=make_oracle(f,actual)
        logs=visits.as_logs(line,f.m,{e:w%(f.m+1) for e,w in actual.items() if w})
        def probe(i,j,word):
            nonlocal tests,direct
            if not f.arbitrary:assert visits.changes(word)==1
            result=oracle(i,j,word)
            if tests%811==0:
                expected=visits.answer(line,logs,word,1<<i,shift=2**j-2**(i+1))
                assert result==expected
                direct+=1
            tests+=1
            return result
        known=f.fixed.copy()
        for e in sorted(f.slots):
            # Recovers only from the answer oracle, fixed structure and
            # earlier answers on the same row. The sender is absent.
            known[e]=f.read(e,known,probe)
        assert known==actual and f.rank(known)==target
        trials+=1
    print(f.N,"ticks",f.m,"names",f.g-1,"losses",("free" if f.arbitrary else "one"),
          "alphabet sizes",dict(counts),"old checks",unique,"decoded",trials,
          "queries",tests,"independent clock comparisons",direct)


if __name__=="__main__":
    for m in [2,3]:
        for free in (False,True):
            check(blocks(m,1,[1,1],1,free),micro=True)
    check(compact(3,1,3,1,1),micro=True)
    for m in (2,3,4):
        for k in (0,1,2):
            for free in (False,True):
                check(blocks(m,k,[2,1,3],2,free),m+4)
            if m>=3:check(compact(m,k,6,3,4),m+4)
    count,u,t,r,h=best_compact(3,1,138)
    print("best within compact construction",u,t,r,h,(count-1).bit_length(),"bits")
    f=compact(3,1,u,t,r)
    assert f.levels()==count
    check(f,7)
    assert (count-1).bit_length()==11516
