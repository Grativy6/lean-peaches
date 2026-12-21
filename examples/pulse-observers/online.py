"""Independent finite checks for anonymous aggregate credit.
No solver and no external packages. Counts and model credits are exact.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import factorial
import json


def block(word, k, p):
    """Candidates for the independent check, on the suffix allowances."""
    n=len(word)
    return word[:p]+(word[p],)*(n-k+1)+word[p+n-k+1:]


def states(word):
    """Refine equivalent states backwards using the two possible inputs.
    The count j can be 0..i after event i. The clock is deliberately public.
    """
    n=len(word)
    nxt=[0]*(n+1)
    widths=[1]
    for i in range(n-1,-1,-1):
        rows=[(word[j],nxt[j],nxt[j+1]) for j in range(i+1)]
        table={}
        nxt=[table.setdefault(row,len(table)) for row in rows]
        windows={word[j:j+n-i] for j in range(i+1)}
        assert len(table)==len(windows)
        widths.append(len(table))
    return tuple(reversed(widths))


def describe(weights):
    return tuple(min(weights[i:]) for i in range(len(weights)))


def compute(n,k,r):
    m=n-k+1
    T=lambda n:n*(n+1)//2
    left=T(max(r,m))
    right=T(r)+T(n-k)
    return T(n)-(min(left,right) if r<k else left)


def simulate(word,k,p):
    """Only the clock and encoded state may choose the next increment."""
    n=len(word)
    code=lambda i,j:j if j<=p else max(p,j-max(0,i+1-k))
    table={}
    for i in range(n):
        for j in range(i+1):
            for mark in [0,1]:
                now=code(i,j)
                result=word[j]*mark,code(i+1,j+mark)
                assert now<k and result[1]<k
                assert table.setdefault((i,now,mark),result)==result
    return table


def short_controls():
    count=0
    for n in range(1,8):
        sizes=range(1,n+1)
        words=product(*(range(j+1) for j in sizes))
        caps=tuple(sizes)
        grid=[[0]*n for _ in range(n)]
        win=[[] for _ in range(n)]
        seen=0
        for word in words:
            seen+=1
            k=max(states(word))
            total=sum(word)
            # Check each original prefix gain, not just the sum.
            assert any(all(x<=y for x,y in zip(word,block(caps,k,p))) for p in range(k))
            zero=next((i for i,x in enumerate(word) if x!=0),n)
            for r in range(min(n-1,zero)+1):
                if total>grid[k-1][r]:
                    grid[k-1][r]=total
                    if r==0:
                        win[k-1]=[word]
                elif r==0 and total==grid[k-1][r]:
                    win[k-1].append(word)
        assert seen==factorial(n+1)
        count+=seen
        for k in sizes:
            assert set(win[k-1])=={block(caps,k,p) for p in range(k)}
            for r in range(n):
                assert max(row[r] for row in grid[:k])==compute(n,k,r)
    return count


def arbitrary_weights():
    count=0
    for weights in product(range(4),repeat=5):
        caps=describe(weights)
        for word in product(*(range(x+1) for x in caps)):
            k=max(states(word))
            assert any(all(x<=y for x,y in zip(word,block(caps,k,p))) for p in range(k))
            count+=1
    return count


def full_grid(n=17):
    out=[]
    for k in range(1,n+1):
        cells=[]
        for r in range(n):
            w=tuple(0 if i<r else i+1 for i in range(n))
            choices=[block(w,k,p) for p in range(k)]
            for j,row in enumerate(choices):
                simulate(row,k,j)
                assert max(states(row))<=k
            best=max(map(sum,choices))
            assert best==compute(n,k,r)
            winners=[j for j,q in enumerate(choices) if sum(q)==best]
            # Tie break by credit at the earliest differing event.
            i=max(winners,key=choices.__getitem__)
            cells.append(dict(total=best,slot=i,distinct=len(set(choices[j] for j in winners))))
        out.append(cells)
    return out


def all_groupings(n=17):
    record=[0]*n
    winner=[[] for _ in range(n)]
    tested=0
    for bars in product((0,1),repeat=n-1):
        j=1
        word=[j]
        for i,x in enumerate(bars,2):
            if x:j=i
            word.append(j)
        # For a nondecreasing word, adjacent windows differ except
        # when both sit in the same constant run. Count those directly.
        runs=Counter(word).values()
        width=max(n-l+1-sum(max(0,r-l) for r in runs) for l in range(1,n+1))
        assert width==n-max(runs)+1
        total=sum(word)
        if total>record[width-1]:
            record[width-1]=total
            winner[width-1]=[]
        if total==record[width-1]:
            winner[width-1].append(tuple(word))
        tested+=1
    for i,group in enumerate(winner):
        k=i+1
        assert len(set(group))==(k if k<n else 1)
        assert set(group)=={block(tuple(range(1,n+1)),k,p) for p in range(k)}
        assert record[i]==compute(n,k,0)
    return tested


def pulse_control():
    r=1-F('590.75')/10**6
    u=F('.081871057880')*F('.0072973525632')
    a=4*u*r*r
    b=4*u*r
    assert 0<a<b
    cases=[]
    for first,last in product((False,True),repeat=2):
        w=0
        for i in range(1,17):
            move=i in {2,4,6,8,10,12,14,15,16}
            if (i==15 and first) or (i==16 and last): move=False
            w=r*(w+(64 if move else 68)*u)
        if not cases:base=w
        assert w==base+a*first+b*last
        # On a skipped 16, deposit either 4r or 0 of the freed 4 units.
        hidden=(4-(0 if first else 4*r))*u*r if last else 0
        assert w-hidden==base+a*int(first or last)
        cases.append([int(first),int(last),float(w),float(w-hidden),float(hidden)])
    assert len({v[2] for v in cases})==4
    assert len({v[3] for v in cases})==2
    return cases


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python with assertions enabled.')
    result=dict(credit_pJ=pulse_control(),ramp_words=short_controls(),
                weight_word_pairs=arbitrary_weights(),seventeen_groupings=all_groupings(),
                cases=full_grid())
    print(json.dumps(result,separators=(',',':')))
