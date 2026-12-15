"""Check the two-Green geometry, distances and the growing parity family.
Python 3.10+ and no other packages. No network or repository is needed.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import gcd

LABELS=(10,13,40,41,52,90,94)
ORBIT=7*11*19
LAPS=(0,2,10,13,15,16,20)
ANCHOR=dict(zip(LABELS, (x+ORBIT*k for x,k in zip(LABELS,LAPS))))


def geometry(left, right, quiet, value=lambda x:x):
    """An explicit calculation from the two rows of crossing prices."""
    a=min(min(left.values()),min(right.values()))
    if min(left.values())>a:
        left,right=right,left
    u=next(x for x in quiet if left[x]==a)
    outsiders=[x for x in quiet if value(x)!=value(u)]
    if not outsiders:
        return (u,),None
    paid={x:min(left[x],right[x]) for x in quiet}
    v=min(outsiders,key=paid.get)
    w=min(outsiders,key=lambda x:paid[x]+left[x])
    rate=min(right.values())-a
    bridge=min(left[x]+right[x] for x in quiet)-2*a
    direct=left[v]-paid[v]
    margin=paid[w]+left[w]-2*paid[v]
    assert min(rate,bridge,direct,margin)>=0
    at=None if rate==0 or margin>=min(bridge,direct) else 2+margin//rate
    return (u,v,w),at


def line(g, quiet, target=lambda x:x):
    return geometry(*({x:abs(p-x) for x in quiet} for p in g),quiet,target)


def two_decision(xs):
    """First fit, unique value if there is one, first price of disagreement."""
    t,value=min(xs,key=lambda pair:pair[0])
    others=[p for p,a in xs if a!=value]
    if not others:
        return t,value,None
    return t,None if min(others)==t else value,min(others)


def until_repeat(left,right,quiet,answer=lambda x:x):
    """Direct minimum-cost recurrence with uncompressed scores for all
    columns. Repeated normalized prices certify all later verdicts here.
    """
    selected,expected=geometry(left,right,quiet,answer)
    base=[min(left[x],right[x]) for x in quiet]
    colors=[answer(x) for x in quiet]
    indices=[quiet.index(x) for x in selected]
    l=tuple(left[x] for x in quiet)
    r=tuple(right[x] for x in quiet)
    seen=set()
    values=(0,0)+(0,)*len(quiet)
    first=None
    t=0
    while values not in seen:
        seen.add(values)
        full=[(p+q,v) for p,q,v in zip(base,values[2:],colors)]
        kept=[full[j] for j in indices]
        assert two_decision(full)==two_decision(kept)
        if first is None and two_decision(full)!=two_decision(kept[:2]):
            first=t
        g0=min(x+y for x,y in zip(l,values[2:]))
        g1=min(x+y for x,y in zip(r,values[2:]))
        q=tuple(min(x+values[0],y+values[1]) for x,y in zip(l,r))
        cheapest=min(g0,g1,*q)
        values=tuple(c-cheapest for c in (g0,g1,*q))
        t+=1
    assert first==expected,(first,expected,selected)
    return t


def cutoff(board):
    """For the ordered seven-label promise only."""
    coords=[board[i] for i in LABELS]
    if any(a>=b for a,b in zip(coords,coords[1:])):
        raise ValueError('The order has changed.')
    L,u,w,_,_,v,R=coords
    a,b,c=u-L,R-v,w-L
    if not 0<a<b<c:
        raise ValueError('The named cheapest pair or its strict inequalities changed.')
    return 2*(c-a)//(b-a) if 2*c<R-L else None


def alternatives():
    """One board and 60 edits. The two spare names can move too."""
    yield frozenset(),ANCHOR.copy()
    for flags in product((False,True),repeat=6):
        moving=frozenset(x for x,t in zip(LABELS[1:],flags) if t)
        if moving.isdisjoint((13,40,90,94)):
            continue
        delta=-ORBIT if (94 in moving and 40 not in moving) else ORBIT
        yield moving,{x:y+delta if x in moving else y for x,y in ANCHOR.items()}


@cache
def points(p,d):
    row=tuple(sum((y*y-x**3+d*d*x)%p==0 for y in range(p)) for x in range(p))
    return row,tuple(row[d*i%p] for i in range(p))


def signals(d):
    """Original, aligned, and signs. These residues are selected inputs
    to the existing two schedules, not a new bound on all positive integers.
    """
    assert gcd(ORBIT,d)==1
    return tuple((points(p,d%p),pow(d,(p-1)//2,p)) for p in (7,11,19))


def observed(board):
    return tuple(signals(board[i]) for i in LABELS)


def decide_edges():
    boards=list(alternatives())
    expected=observed({i:i for i in LABELS})
    edges=list(combinations(LABELS,2))
    counts=Counter()
    stable={}
    for n,(s,board) in enumerate(boards):
        assert observed(board)==expected
        change=cutoff(board)
        counts[change]+=1
        quiet=[board[i] for i in LABELS[1:-1]]
        greens=(board[10],board[94])
        assert line(greens,quiet)[1]==change
        if change not in stable:
            left,right=({x:abs(g-x) for x in quiet} for g in greens)
            stable[change]=until_repeat(left,right,quiet)
        for u,v in edges:
            assert (board[v]-board[u]==ANCHOR[v]-ANCHOR[u])==((u in s)==(v in s))
    assert counts=={8:1,14:4,16:4,20536:4,None:48}
    print('Cutoffs among the 61 challenge rosters:',counts)
    print('Visited price vectors for one example of each:',stable)

    def possible(tests):
        return {cutoff(b) for _,b in boards if all(b[v]-b[u]==ANCHOR[v]-ANCHOR[u] for u,v in tests)}
    def connected(tests):
        reached={10}
        for _ in range(6):
            for i,j in tests:
                if {i,j}&reached:
                    reached.update((i,j))
        return reached
    # This is a direct finite check in addition to the parity proof.
    for size in range(5):
        when=ever=0
        for probes in combinations(edges,size):
            results=possible(probes)
            vertices=connected(probes)
            assert (None not in results)==({40,94}<=vertices)
            assert (results=={8})==({13,40,90,94}<=vertices)
            when+=results=={8}
            ever+=None not in results
        if size<2:assert not ever
        if size<4:assert not when
        print('Number of probes',size,'decide whether',ever,'decide when',when)


def block(n,large=True):
    """n is the number of Green stops here. Blocks use n−1 as the Lean parameter."""
    if not large and n!=3:
        raise ValueError('Use the small display with three green stops.')
    h=2*ORBIT if large else 2
    length=10*n**2*h if large else 100
    g=[10+i*length for i in range(n)]
    a=[(3 if large else 1)+h*(n-1-i) for i in range(n)]
    b=[(30+h*n if large else 8)+h*i*i for i in range(n)]
    q=[d for i in range(n) for d in (g[i]+a[i],g[i]+b[i])]
    if large:
        assert all(signals(z)==signals(10) for z in g)
        assert all(signals(z)==signals(40 if z%2==0 else 13) for z in q)
    assert len(set(g+q))==len(g+q)==3*n
    best={z:{z:min(abs(y-z) for y in g)} for z in q}
    assert [z for z in best if best[z][z]==min(a)]==[g[-1]+a[-1]]
    milestones=[]
    for t in range(1,4*n):
        points=g if t%2 else q
        best={key:{z:min(paid+abs(x-z) for x,paid in prior.items()) for z in points}
              for key,prior in best.items()}
        if t%4==1:
            j=t//4
            budget=2*b[j]+4*j*a[j]
            totals=[min(best[x].values()) for x in q if x%2==0]
            assert totals==[budget+2*h*(i-j)**2 for i in range(n)]
            affordable=[x for x in q if min(best[x].values())<=budget]
            assert [x for x in affordable if x%2==0]==[g[j]+b[j]]
            assert g[-1]+a[-1] in affordable
            milestones.append((t,budget))
    return g,q,milestones


def check():
    for i,j,k in product(range(3),repeat=3):
        q=[13,40+i*ORBIT,41+j*ORBIT,52+k*ORBIT,90]
        expected=54 if not i else 56 if not j else None
        assert line([10,94],q)[1]==expected
        assert list(map(signals,q))==list(map(signals,[13,40,41,52,90]))
        until_repeat({x:abs(x-10)for x in q},{x:abs(x-94)for x in q},q)
    print('27 independent lifts checked through repeated price vectors.')
    count=0
    # This includes rosters outside the interval and weighted bipartite
    # costs which need not themselves be induced by distances on a line.
    for edges in product(range(1,5),repeat=6):
        l=dict(enumerate(edges[:3]))
        r=dict(enumerate(edges[3:]))
        for f in (lambda x:x,lambda x:x==0,lambda x:x==1,lambda x:x==2,lambda x:True):
            until_repeat(l,r,[0,1,2],f)
            count+=1
    print(count,'small price/answer models verified through their entire switch behavior.')
    decide_edges()
    print('Pencil instance',block(3,False))
    for n in range(1,11):
        g,q,proof=block(n)
        assert len(proof)==n
    print('Every forced even row for 1 through 10 Green stops matched complete path costs.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    check()
