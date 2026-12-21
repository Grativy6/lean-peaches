"""Concrete terminal populations, in chronological order. Python 3.11+.

Never enumerates all masks for the 49-ring. The large examples enumerate
every repeated mask and only the changed part of the two populations.
The ordinary unedited part is identical. All checks are integer arithmetic.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
import json
import sys
from pathlib import Path


def conflicts(h):
    """All repeating, nonconstant, terminal-change words. Remove duplicates."""
    return {(''.join(v)+'1')*(h//d) for d in range(2,h) if h%d==0
            for v in product('01',repeat=d-1) if '0' in v}


def repeated(w):
    # Independent of the block decomposition.
    return w in (w+w)[1:-1]


def marks(s):
    return tuple(i+1 for i,b in enumerate(s) if b=='1')


def screen(s,m=1):
    a=marks(s)
    return len(a), a[-m:]


def movie(w,k,m):
    """First display + all subsequent flags. At minimum all later flags are holds."""
    return screen(w[:k],m), w[k:]


def klass(p,k):
    # One date and the exact suffix up to the first of the two final forks.
    (f,dates),tail=movie(p,k,1)
    return (f,dates[-1] if dates else 0,tail)


def members(k,key):
    """Members in this group without inspecting the other groups."""
    f,r,tail=key
    if not r:
        yield '0'*k+tail
        return
    for change in combinations(range(r-1),f-1):
        a=['0']*k
        a[r-1]='1'
        for i in change:
            a[i]='1'
        yield ''.join(a)+tail


def construct(h, bad, k):
    """Select two sets of parents. A parent needs both symbols to be legal
    unless it is assigned to the side that forbids one symbol. Pad as little
    as possible. Check all cells where a nonzero transfer occurs.
    """
    blocks=defaultdict(lambda:[set(),set()])
    for w in bad:
        parent=w[:-2]
        blocks[klass(parent,k)][int(w[-2])].add(parent)
    shift={}
    for tag,(first,second) in sorted(blocks.items()):
        assert first.isdisjoint(second)
        f,r,_=tag
        size=comb(r-1,f-1) if r else 1
        assert 2*max(len(first),len(second))<=size
        needed=abs(len(first)-len(second))
        fill=first if len(first)<len(second) else second
        if needed:
            for p in members(k,tag):
                if p in first or p in second:
                    continue
                assert klass(p,k)==tag
                fill.add(p)
                needed-=1
                if not needed:
                    break
        assert len(first)==len(second)
        for p in sorted(first | second):
            assert p not in shift and '0' in p and '1' in p
            shift[p]=1 if p in first else -1
    edits=Counter()
    for p,s in shift.items():
        edits[p+'11']=s
        edits[p+'01']=-s
        assert not repeated(p+('11' if s==1 else '01'))
    assert all(edits[w]==-1 for w in bad)
    return edits


def unchanged(edits,read):
    net=Counter()
    for w,v in edits.items():
        net[read(w)]+=v
    return not any(net.values())


def oracle(h,bad,edits):
    """Full second computation on small rings. Reconstruct every clock cell,
    all earlier individual weights, raw coverage and readable terminal inputs.
    """
    assert bad == {z for mask in range((1<<(h-1))-1)
                   if repeated(z:=f'{mask:0{h-1}b}'+'1')}
    if edits is None:
        # A two-change ring with singleton penultimate prefix.
        x='0'*(h//2-1)+'1'
        w=x+x
        assert w in bad
        parents=[f'{p:0{h-1}b}' for p in range(1<<(h-1))]
        t=screen(w[:-1])
        assert sum(screen(p)==t for p in parents)==1
        return
    w0='0'*h
    base={f'{i:0{h-1}b}'+'1':1 for i in range(1<<(h-1))}
    base[w0]=1
    now={w:base[w]+edits[w] for w in base}
    assert set(edits)<=base.keys()
    assert sum(now.values())==1+(1<<(h-1)) and min(now.values())>=0
    assert all(not repeated(w) for w,n in now.items() if n and '0' in w and w[-1]=='1')
    covered={w[:-2] for w,n in now.items() if n and '0' in w and w[-1]=='1'}
    assert len(covered)==1<<(h-2)
    for j in reversed(range(h+1)):
        left,right=Counter(),Counter()
        for w,a in base.items():
            left[screen(w)]+=a
            right[screen(w)]+=now[w]
        assert left==right
        if j<=h-2:
            assert now==base
        parent0,parent1=Counter(),Counter()
        for w in base:
            parent0[w[:-1]]+=base[w]
            parent1[w[:-1]]+=now[w]
        now,base=parent1,parent0


def impossible(h,bad,k,m):
    # At least one sparse periodic word has an injective camera record.
    # The first observation lists every change so far. The suffix is literal.
    # This is a sufficient obstruction, independent of the constructive shift.
    return any(w[:k].count('1')<=m for w in bad)


def lens(h,bad,edits):
    """A single design is confronted with all feasible observers, together.
    At and after h, the minimal law has frozen. Tests only go through h+1.
    """
    d=max((i for i in range(2,h) if h%i==0),default=0)
    group=[]
    tried=0
    for k in range(h+2):
        for m in range(1,min(1+(h//d if d else 7),h)+1):
            ok = (not d or (h%2==1 and (k>=(m+1)*d if k<h else m<h//d)))
            if h%2==1 and bad:
                assert impossible(h,bad,k,m) != ok
            if edits is not None:
                if k<=h and bad:
                    # The threshold theorem only needs one common design.
                    # Pooling all forecasts is a strictly stronger control.
                    if ok:
                        group.append((k,m))
                    else:
                        assert not unchanged(edits,lambda w:movie(w,k,m))
            tried+=1
    if edits:
        # The signatures are computed ONLY on changed entries. A tuple
        # represents joined readings on the very same history.
        assert unchanged(edits,lambda w:tuple(movie(w,k,m) for k,m in group))
    return tried,len(group)


def visit(h):
    bad=conflicts(h)
    assert all(repeated(x) for x in bad)
    d=max((j for j in range(2,h) if h%j==0),default=0)
    even=h>=4 and h%2==0
    if even:
        assert '0'*(h//2-1)+'1'+'0'*(h//2-1)+'1' in bad
    edits=None if even else construct(h,bad,2*d)
    if edits is not None:
        for i in range(h+1):
            assert unchanged(edits,lambda w:screen(w[:i]))
        assert unchanged(edits,lambda w:w[:-2])
    if h<=19:
        oracle(h,bad,edits)
    tried,joined=lens(h,bad,edits)
    return dict(h=h,bad=len(bad),cases=(1<<(h-1))+1,
                first=(None if even else 2*d),moves=(None if even else len(edits)//2),
                tests=tried,joined=joined)


def main():
    hs=[*range(2,22),25,27,33,35,49]
    rows=[visit(h) for h in hs]
    print('H, repeated words, cases, first one-date hiding time, cases moved, tested, pooled')
    for x in rows:
        print(*(x[key] for key in x))
    print('All masks and raw prefixes through 19. Repeated words and edits only above 19.')
    print(sum(x['tests'] for x in rows),'camera settings surveyed.')
    return rows


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    if sys.argv[1:]:
        raise SystemExit("No arguments expected.")
    results=main()
    path=Path(__file__).with_name('timeline.json')
    if path.exists():
        assert results==json.loads(path.read_text(encoding='utf-8'))
        print('Saved timeline reproduced.')
    else:
        print(json.dumps(results,separators=(',',':')))
