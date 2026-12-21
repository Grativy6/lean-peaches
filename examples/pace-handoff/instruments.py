"""Exact external controls. No Lean, search engine or measured constants.

Small clock displays use rational arithmetic. Populations use one Python
integer per binary input. The fill simulation replays adjacent choices
from the frozen past rather than evaluating a terminal price formula.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
import json
import sys


def transitions(h):
    return [(r, f, Q(f,r), Q(f+1,h))
            for f in range(1,h-1) for r in range(f,h)]


def lit(h):
    return all(a!=b for _,_,a,b in transitions(h))


def first(turns):
    h=max(3,turns+1)
    while not lit(h):
        h+=1
    return h


def ordinary_prime(h):
    # Retrospective label. Never called by the pace test or deadline search.
    return h>=2 and all(h%j for j in range(2,isqrt(h)+1))


def bins(h,q):
    def mark(rate):
        return min(q-1, (q*rate.numerator)//rate.denominator)
    return [(r,f) for r,f,a,b in transitions(h) if mark(a)==mark(b)]


def ordered(h):
    # Independently stab each half-open interval (small,large].
    # Next cut is at the earliest still unhit right endpoint.
    pairs=sorted((max(a,b),min(a,b)) for _,_,a,b in transitions(h))
    cuts=[]
    for large,small in pairs:
        if not cuts or small>=cuts[-1]:
            cuts.append(large)
    return cuts


def clocks(t,values):
    """Each input uses bit zero for gap one. All entries exclude the one quiet spare."""
    table=Counter()
    for word,c in enumerate(values):
        assert 0<=c and isinstance(c,int)
        table[word.bit_length(),word.bit_count()]+=c
    expected={(0,0):1}
    for r in range(1,t+1):
        for f in range(1,r+1):
            expected[r,f]=comb(r-1,f-1)
    unit=sum(values)//(1<<t)
    assert table=={p:c*unit for p,c in expected.items()}


def replay(h,freeze):
    """Start uniformly. Split each entry equally except on the chosen
    one-hold cell, where the earliest slots are filled first.
    No expected terminal count is supplied to this construction.
    """
    t=h-1
    units=[1<<t]
    for j in range(t):
        assert all(x%2==0 for x in units)
        change=[x//2 for x in units]
        if j>=freeze:
            hot=[(1<<j)-1-(1<<i) for i in range(j-1)]
            due=sum(change[i] for i in hot)
            for i in hot:
                change[i]=min(units[i],due)
                due-=change[i]
            assert due==0
        new=[x-y for x,y in zip(units,change)] + change
        assert all(new[i]+new[i+len(units)]==x for i,x in enumerate(units))
        units=new
        if j+1<=freeze:
            assert min(units)==max(units)==(1<<(t-j-1))
        clocks(j+1,units)
    # Append a change to every ordinary unit, plus one extra all-hold case.
    # Every later flag is a hold. Later clock reports are therefore identical.
    total=Counter({0:1})
    for w,u in enumerate(units):
        total[w.bit_count()+1]+=u
    assert total=={0:1,**{f+1:comb(t,f) for f in range(t+1)}}
    assert sum(total.values())==1+(1<<t)
    loads=[units[(1<<t)-1-(1<<i)] for i in range(t-1)]
    assert sum(loads)==t-1 and loads[-1]==1
    assert sum(v>0 for v in loads)==2+(t-3)//(1<<(t-freeze))
    return loads


def run():
    # A retrospective comparison and an exhaustive check of each clear margin.
    for h in range(3,122):
        assert lit(h)==ordinary_prime(h)
        if lit(h):
            p=transitions(h)
            margin=min(abs(x-y) for _,_,x,y in p)
            assert margin==Q(1,h*(h-1))
            assert [(r,f) for r,f,x,y in p if abs(x-y)==margin]==[(h-1,h-2)]
            assert len(ordered(h))+1==2*h-3
            assert bins(h,(h-1)**2)
            if h<=43:
                assert all(not bins(h,q) for q in range((h-1)**2+1,h*(h-1)+1))
    assert [first(i) for i in [1,2,3,16,17,18,19,20,21,22]]==[3,3,5,17,19,19,23,23,23,23]
    assert first(17)==19 and first(19)==23
    print('Rate criterion, unique minimum and ordered display checked for H=3..121.')
    report=[bins(19,q) for q in range(1,513)]
    assert all(report[:164]) and not report[164]
    assert report[165]==[(17,8),(17,9)]
    assert report[255]==[(16,5)] and not report[256]
    assert report[323] and not any(report[324:])
    print('Equal bins at 19. First 165, 166 misses two, 256 misses one, permanent from 325.')
    for h in range(4,13):
        for k in range(2,h):
            replay(h,k)
    tab=[replay(19,k) for k in range(2,19)]
    for k,r in enumerate(tab,2):
        print('Gap',k,'kept exactly. Support',sum(bool(b) for b in r),'loads',*r)
    assert tab[-3]==[4]*4+[0]*12+[1]
    assert tab[-2]==[2]*8+[0]*8+[1]
    print('All prefixes and displayed totals checked at H=4..12 and H=19, k=2..H-1.')
    return {'first':[first(i) for i in range(1,50)],'loads':tab,
            'misses':[len(b) for b in report],'cuts':[str(x) for x in ordered(19)]}


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    if sys.argv[1:]:
        raise SystemExit('No arguments expected')
    expected=Path(__file__).with_name('readings.json')
    data=run()
    if expected.exists():
        assert json.loads(expected.read_text(encoding='utf-8'))==data
        print('Saved readings reproduced.')
    else:
        print(json.dumps(data,separators=(',',':')))
