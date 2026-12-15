"""Verify raw decisions, label inversion and mergers against independent controls."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from turns import Line,Book,answer,canonical,raw_table,join_tables,brute_size
from upgrade import L,encode,decode,old_views


def support(line,logs,exc):
    return sum(bit for j,bit in enumerate(line.bit.values()) if
               any(x&bit and exc[j]!=k for k,x in enumerate(logs,1)))


def view(line,log,clock):
    if clock:
        return tuple(line.reach(log&~s) for s in [0,*line.bit.values()])
    return tuple(bool(line.fitting(up)&(log&~s)) for up in range(1<<line.n)
                 for s in [0,*line.bit.values()])


def all_small():
    line=Line(2)
    for m in (2,3):
        rows=list(product(range(1,8),repeat=m))
        schedules=list(product(range(m+1),repeat=3))
        for clocks in [False,True]:
            words=[view(line,x,clocks) for x in range(8)]
            trace,reverse={},{}
            for logs in rows:
                responses=tuple(words[support(line,logs,e)] for e in schedules)
                table=canonical(line,m,raw_table(line,logs),clocks)
                assert trace.setdefault(table,responses)==responses
                assert reverse.setdefault(responses,table)==table
                assert responses==tuple(words[sum(1<<i for i,x in enumerate(table)
                                                   if x and e[i]!=x)] for e in schedules)
            assert len(trace)==brute_size(line,m,clocks)
            print("small names",m,"all clocks",clocks,"raw menus",len(rows)*len(schedules),"classes",len(trace))


def shifted():
    line=Line(3)
    a,b,c,d,e=[line.bit[x] for x in [(0,1),(0,2),(1,3),(2,3),(0,3)]]
    first=(a,b|c|d,b|c|d)
    second=(a|e,b|c|d,b|c|d)
    verdicts=[view(line,g,False) for g in range(64)]
    affine=[view(line,g,True) for g in range(64)]
    for exc in product(range(4),repeat=6):
        assert verdicts[support(line,first,exc)]==verdicts[support(line,second,exc)]
    for who in range(4):
        exc=[who]*6
        assert affine[support(line,first,exc)]==affine[support(line,second,exc)]
        for shift,up,dropped in product([0,*line.shifts],range(8),[0,*line.bit.values()]):
            assert len({line.accepts(support(line,g,exc),up,dropped,offset=shift)
                        for g in (first,second)})==1
    x=[1,0,0,0,0,0]
    assert [line.accepts(support(line,g,x),1,b,offset=6) for g in (first,second)]==[False,True]
    print("shared witness: 229376 nominal comparisons and 896 global-clock comparisons. Joint differs.")
    def pair(w,k):
        return (k*k/(4*(w+12)**3),
                *[k*(13-s)/((w+2*s)*(w+26)) for s in (7,9,6)])
    assert pair(2,Q(1))==(Q(1,10976),Q(3,224),Q(1,140),Q(1,56))
    assert pair(14,Q(5,2))==(Q(25,281216),Q(3,224),Q(1,128),Q(7,416))


def labels():
    for m in (2,3):
        book=Book(3,m)
        for i in range(book.total):
            s=book.decode(i)
            assert s==canonical(book.line,m,s)
            assert book.encode_table(s)==i
        print("all three-link labels",m,book.total)
    rng=Random(65023)
    checks=0
    for m in (2,3,4,17):
        book=Book(4,m)
        for _ in range(600):
            logs=[rng.randrange(1,1024) for _ in range(m)]
            more=[rng.randrange(1,1024) for _ in range(m)]
            merged=[x|y for x,y in zip(logs,more)]
            a,b=raw_table(L,logs),raw_table(L,more)
            v=old_views(a,m)
            assert decode(v,encode(logs))==canonical(L,m,a,True)
            code=book.encode(logs)
            assert book.decode(code)==canonical(L,m,a)
            assert book.merge(code,book.encode(more))==book.encode(merged)
            rank=rng.randrange(book.total)
            assert book.encode_table(book.decode(rank))==rank
            for clocks in (True,False):
                u=canonical(L,m,a,clocks)
                vv=canonical(L,m,b,clocks)
                z=canonical(L,m,join_tables(m,u,vv),clocks)
                assert z==canonical(L,m,raw_table(L,merged),clocks)
                for _ in range(3):
                    ex=[rng.randrange(m+1)for _ in range(10)]
                    shift=rng.choice([0,*L.shifts]) if clocks else 0
                    live=rng.randrange(16)
                    drop=rng.choice([0,*L.bit.values()])
                    assert answer(L,z,ex,live,drop,shift)==L.accepts(support(L,merged,ex),live,drop,offset=shift)
                    checks+=1
    print("four-link mergers and upgrades",2400,"direct mixed checks",checks)


def independent_closures():
    line=Line(4)
    for clocks in (False,True):
        # Largest raw list in each identical response class by direct enumeration.
        keys=[view(line,g,clocks) for g in range(1024)]
        largest={}
        for g,k in enumerate(keys):
            largest[k]=largest.get(k,0)|g
        for g,k in enumerate(keys):
            t=tuple(4 if g>>j&1 else 0 for j in range(10))
            s=canonical(line,3,t,clocks)
            assert sum(1<<i for i,x in enumerate(s) if x)==largest[k]
        print("distinct closures including empty",clocks,len(largest))

if __name__=="__main__":
    all_small()
    shifted()
    labels()
    independent_closures()
