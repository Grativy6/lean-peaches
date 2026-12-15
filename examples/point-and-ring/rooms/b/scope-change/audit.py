"""Compare the receiver against direct calculations on the clocks and sources."""
import itertools
from hashlib import sha256
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
from reader import Line, OldReport, pooled, pack, tags, extend
from prices import old

HERE=Path(__file__).resolve().parent
L=Line(4)
ignored=(0,*L.bit.values())


def turns(a,c,u,v):
    return F(c)*(v-u)/((a+2*u)*(a+2*v))


def deficits(a,c,t):
    return F(c*c,4*(a+2*t)**3)


def physical():
    for width,strength,expected in [(2,1,(F(1,864),F(1,48),F(1,24))),
                                    (18,7,(F(49,42592),F(1,48),F(3,88)))]:
        values=(deficits(width,strength,2),turns(width,strength,3,5),turns(width,strength,2,5))
        assert values==expected
        print("width",width,"strength",strength,"marks",*map(str,values),
              "squared peak radius",(width+6)//2)


def raw_cycles(t,up,log):
    """Use literal timestamps. Search for a return for each pressure."""
    graph={s:set() for s in t}
    edges=[(t[i],1+2*t[i]) for i in range(4) if up>>i&1]
    for (a,b),f in L.bit.items():
        if log&f:graph[t[b]].add(t[a])
    for a,b in edges:graph[a].add(b)
    for a,b in edges:
        seen=set()
        todo=[b]
        while todo:
            y=todo.pop()
            if y==a:return True
            if y not in seen:
                seen.add(y)
                todo.extend(graph.get(y,()))
    return False


def rational_clocks():
    clocks=[(1,j) for j in [0,1,2,4,6,8,12,14,15]]+[
        (2,1),(F(1,3),0),(F(3,2),F(7,2)),(F(99,100),0)]
    tests=0
    views=[]
    for rate,offset in clocks:
        t=[rate*(2**i-1)+offset for i in range(5)]
        for up in range(16):
            raw=[raw_cycles(t,up,g) for g in range(1024)]
            assert all(x==L.accepts(g,up,rate=rate,offset=offset) for g,x in enumerate(raw))
            if rate==1 and offset in (0,*L.shifts):
                views.append(raw)
            tests+=len(raw)
    print(tests,"literal clock and pressure-mask comparisons",len(clocks),"clocks")
    assert len(views)==112
    # Each possible ignored name reduces a raw log to another raw log.
    codes=[L.essential(g) for g in range(1024)]
    signatures=[bytes(row[g&~skip] for row in views for skip in ignored) for g in range(1024)]
    assert all(signatures[g]==signatures[codes[g]] for g in range(1024))
    assert len(set(signatures))==len(set(codes))==884
    print("affine menu",len(signatures)*len(signatures[0]),"answers, 883 nonempty classes")
    # Substitution under arbitrary pooled additions.
    for g in range(1024):
        for h in range(1024):
            assert codes[g|h]==codes[codes[g]|codes[h]]
    print("1048576 mergers of clock summaries")
    # Each positive jump is indispensable, even keeping all other jumps.
    for shift,(i,j) in sorted(L.shifts.items()):
        a=L.bit[i,i+1]|L.bit[j-1,j]
        b=a|L.bit[i,j]
        assert old.C[a]==old.C[b]
        for off in (0,*L.shifts):
            changed=any(L.accepts(a,up,s,offset=off)!=L.accepts(b,up,s,offset=off)
                        for s in ignored for up in range(16))
            assert changed==(off==shift)
        print("only",shift,"separates",a,b)


def local():
    book=old.Labels(3)
    labels=[book.encode(list(x)) for x in [(17,17,17),(19,19,19),(1,17,17),(16,17,17)]]
    assert labels==[122]*4
    goal=book.decode(122)
    report=OldReport(L,goal[1])
    assert report.decode(report.possible)==(31,31,31)
    assert set(report.outcomes(7,1,1,offset=2))=={False,True}
    assert set(report.outcomes(1,1))=={False,True}
    assert set(report.outcomes(7,1,1,offset=2,add=2))=={True}
    assert set(report.outcomes(7,1,1,offset=2,add=1))=={False,True}
    # Directly enumerate every raw compatible input within the analytic upper bound.
    pools=[set() for _ in range(8)]
    valid=0
    for logs in itertools.product(range(1,32),repeat=3):
        match=old.projections(logs)==goal
        assert match==report.valid(report.atom(1,logs[0])|report.atom(2,logs[1])|report.atom(4,logs[2]))
        if not match:continue
        valid+=1
        for group in range(8):pools[group].add(pooled(logs,group))
    print("old label",122,"compatible nonempty triples",valid)
    stats=Counter()
    for group,up,skip,offset in itertools.product(range(1,8),range(16),ignored,[0,*L.shifts]):
        found=report.outcomes(group,up,skip,offset=offset)
        exact={L.accepts(log,up,skip,offset=offset) for log in pools[group]}
        assert set(found)==exact
        for answer,logs in found.items():
            assert min(logs)>0 and old.projections(logs)==goal
            assert L.accepts(pooled(logs,group),up,skip,offset=offset)==answer
        stats["open" if len(found)>1 else "yes" if True in found else "no"]+=1
    print("all",sum(stats.values()),"label 122 queries",sorted(stats.items()))
    assert sum(stats.values())==8624


def rosters():
    checks=0
    # Every family on three names. A teaching example of union sufficiency.
    for family in range(256):
        rows=[t for t in range(8) if family>>t&1]
        basis=pack(rows)
        for target in range(8):
            composed=target in rows
            from_basis=0
            for t in basis:
                if not t&~target:from_basis|=t
            expected=0
            for t in rows:
                if not t&~target:expected|=t
            assert from_basis==expected and (not composed or from_basis==target)
            if from_basis!=target:
                # Each name has its own dummy turn. Only a first-link test is requested.
                uncovered=target&~from_basis
                x=uncovered&-uncovered
                a=[16|(0 if target>>i&1 else 1) for i in range(3)]
                b=[a[i]|int(bool(x>>i&1)) for i in range(3)]
                assert all(pooled(a,t)==pooled(b,t) for t in rows)
                assert not pooled(a,target)&1 and pooled(b,target)&1
            checks+=1
    print(checks,"eligibility menus and target pools, including uncovered witnesses")
    tests=0
    for logs in itertools.product((1,2,4,17,19,31,657),repeat=3):
        views={t:L.essential(pooled(logs,t)) for t in tags(3)}
        for group in (0,3,5,6,7):
            assert extend(L,views,group,add=6)==L.essential(pooled(logs,group)|6)
            tests+=1
    print(tests,"whole-profile extensions")

if __name__=="__main__":
    physical()
    rational_clocks()
    local()
    rosters()
