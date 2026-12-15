"""Verify the capacity planner and small independently solved query games."""
from visits import (HERE,groups,shape,price,plan_for,branch,capacity,build,reply,
                    cutoff,walk,run,partitions)
from functools import lru_cache
from itertools import product
from collections import Counter
import sys


def verify(b,t,limits):
    m,h=shape(b,t)
    cost,node=plan_for(b,t,limits)
    if cost is None:
        return None
    assert node.size>=m and not node.gaps
    g=groups(b,t)
    assert m==len(g)
    tests=0
    reps=[block[0] for block in g]
    def look(cur,xs,r,total):
        nonlocal tests
        if len(xs)==1:
            tests+=len(g[xs[0]])
            return total
        assert r<len(limits) and cur.children
        batch,children=branch(b,t,cur,xs,reps)
        assert len(batch)<=limits[r]
        assert all(u>=0 and v>=0 for u,v in batch)
        assert len(xs)==sum(len(z) for _,z in children.values())
        for word,(_,zs) in children.items():
            for i in zs:
                for d in g[i]:
                    # Apply the raw inequalities without any formula for gap or cuts.
                    assert tuple((u if u<b-2*d else b-2*d)+
                                 2*(v if v<d else d)<=t for u,v in batch)==word
        return max(look(child,ys,r+1,total+len(batch)) for child,ys in children.values())
    worst=look(node,list(range(m)),0,0)
    assert cost==worst and tests==b//2+1,(b,t,limits,cost,worst)
    return cost


def clear():
    build.cache_clear()
    capacity.cache_clear()


def grid():
    # The shape, rather than the physical allowances, determines the abstract game.
    limits=[(1,2),(2,1),(2,5),(4,4),(3,3,3),(1,1,3,3),(2,2,2,2),
            (2,0,3,1,2),(1,3,1,2,2),(1,2,1,2,1,2),(2,)*7,(1,)*8]
    cells={}
    for b in range(401):
        for t in range(b):
            cells[shape(b,t)]=(b,t)
    print("Distinct shapes for t<b",len(cells),flush=True)
    for limit in limits:
        stats=Counter()
        for b,t in cells.values():
            k=verify(b,t,limit)
            stats["no plan" if k is None else "pass"]+=1
        print("slots",limit,"replayed",stats["pass"],"no plan",stats["no plan"],flush=True)
        clear()


def partitions_direct(b,t):
    # Generate distinct real questions, then breadth-first enumerate
    # all batch partitions. The counts use the original splits, no compression.
    n=b//2+1
    full=(1<<n)-1
    tests={sum(1<<d for d in range(n) if min(b-2*d,u)+2*min(d,v)<=t)
           for u,v in product(range(b+1),repeat=2)}
    costs={(full,):0}
    queue=[(full,)]
    for state in queue:
        for mask in tests:
            new=tuple(sorted(y for x in state for y in (x&mask,x&~mask) if y))
            if new not in costs:
                queue.append(new)
                costs[new]=costs[state]+1
    final=max(costs,key=len)
    assert len(final)==shape(b,t)[0]
    bad=n+1
    @lru_cache(None)
    def shortest(xs,limits):
        if sum(bool(x&xs) for x in final)==1:
            return 0
        if not limits:
            return bad
        best=bad
        for parts,q in costs.items():
            if q>limits[0] or q>=best:
                continue
            y=q+max(shortest(xs&x,limits[1:]) for x in parts if xs&x)
            best=min(best,y)
        return best
    count=0
    for r in range(1,5):
        for limits in product([1,2,3],repeat=r):
            got=shortest(full,limits)
            pred=verify(b,t,limits)
            assert pred==(None if got==bad else got),(b,t,limits,got,pred)
            count+=1
    return count,len(costs)


def small():
    checks=[partitions_direct(b,t) for b in range(14) for t in range(b+1)]
    print("independent games",len(checks),"batch partitions",sum(x[1] for x in checks),
          "optimal schedules checked",sum(x[0] for x in checks))
    clear()


def examples():
    for b,n,limits,answer in [(12,9100,(1,2),None),(12,9100,(2,1),3),
                  (12,9100,(1,3),4),(12,9100,(3,1),3),
                  (68,758,(4,4),8),(68,758,(2,5),7),
                  (158,288,(1,1,2,3),None),(158,288,(1,1,3,2),None),
                  (158,288,(1,1,3,3),7)]:
        t=cutoff(n)
        found=verify(b,t,limits)
        print(b,n,t,limits,"minimum",found)
        assert found==answer
    for cap in (318,319,1504,None):
        t=cutoff(cap)
        for n in (1,2,3,4,5,17,35):
            for r in range(9):
                q=verify(137,t,(n,)*r)
                if q is not None:
                    print("cap",cap,"maximum",n,"minimum visits",r,"replies at that limit",q)
                    break
    assert price(1,1,())==0 and price(2,1,()) is None
    for t in (136,30):
        for r in range(1,8):
            q=verify(137,t,(35,)*r)
            print("bill 137, cutoff",t,"rounds",r,"questions",q)
    paths=Counter()
    for d in range(80):
        sizes=[]
        def ask(menu):
            sizes.append(len(menu))
            return [reply(158,150,d,z) for z in menu]
        assert walk(158,150,(1,1,3,3),ask)==[d]
        paths[tuple(sizes)]+=1
    assert paths=={(1,1,2,3):42,(1,1,3,2):38}
    print("adaptive batch lengths",dict(paths))
    for d in (0,15):
        run(158,150,d,(1,1,3,3))
    for bad in ([],[False]*6,[0]):
        try:
            walk(158,150,(1,1,3,3),lambda _:bad)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted malformed batch")


if __name__=="__main__":
    examples()
    if "--small" in sys.argv:
        small()
    if "--grid" in sys.argv:
        grid()
