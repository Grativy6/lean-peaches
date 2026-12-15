"""Visit-dependent turn eligibility. Visit j covers turns completed at tick j.
Endpoint indices are 0..n. Source names are 1..m. Zero means no exclusion.
The returned masks describe the largest compatible input, never provenance.
"""
from itertools import combinations,product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"scope-change"))
from reader import Line


def changes(seq):
    return sum(x!=y for x,y in zip(seq,seq[1:]))


def threshold(n,m,k,clocks):
    if n<1 or m<2 or k<0:raise ValueError("invalid policy")
    if clocks:
        if k>=n-1:return 0
        if not k:return n-1
        if k==n-2:return 1
        return n-2
    if not k and m>n:return max(n-2,0)
    return max(0,min(n-1,n*(n+1)//2-k-1))


def schedules(n,m,r,allow_zero=False):
    # Enumerate the runs, without first enumerating every visit sequence.
    names=range(0 if allow_zero else 1,m+1)
    for cost in range(min(n-1,r)+1):
        for cuts in combinations(range(1,n),cost):
            lengths=[j-i for i,j in zip((0,)+cuts,cuts+(n,))]
            for pattern in product(names,repeat=cost+1):
                if changes(pattern)==cost:
                    yield tuple(name for name,h in zip(pattern,lengths) for _ in range(h))


def checked(line,logs):
    if len(logs)<2 or any(not (0<x<=line.names) for x in logs):
        raise ValueError("nonempty log required for every source")


def row_masks(line):
    out=[0]*line.n
    for (i,j),flag in line.bit.items():out[j-1]|=flag
    return out


def visible(rows,logs,word):
    mask=0
    for name,log in enumerate(logs,1):
        miss=sum(e for e,w in zip(rows,word,strict=True) if w==name)
        mask|=log & ~miss
    return mask


def closure(line,log,k,clocks):
    if not clocks:
        full=log
        for (i,j),flag in line.bit.items():
            if log&flag:continue
            if sum(1 for (a,b),bit in line.bit.items() if log&bit and i<=a<b<=j)>k:
                full|=flag
        return full
    if k>=line.n-1:return log
    out=line.names
    held=[f for f in line.bit.values() if f&log]
    for skip in combinations(held,min(k,len(held))):
        out &= line.reach(log^sum(skip)) | log
    return out


def by_runs(line,logs,k,r,clocks=True,allow_zero=False,cache=None):
    checked(line,logs)
    rows=row_masks(line)
    m=len(logs)
    largest=[line.names]*m
    for w in schedules(line.n,m,r,allow_zero):
        live=visible(rows,logs,w)
        keep=cache[live] if cache is not None else closure(line,live,k,clocks)
        for h in range(m):
            miss=sum(b for b,z in zip(rows,w) if z==h+1)
            largest[h]&=keep|miss
    return tuple(largest)


def global_masks(logs):
    return [merge(logs[:who]+logs[who+1:]) for who in range(len(logs))]


def merge(logs):
    value=0
    for x in logs:value|=x
    return value


def fixed(line,logs,k,r):
    """Nominal clock. Dynamic program for the cheapest number of remaining
    intervals within a candidate's span, for each fixed last choice."""
    checked(line,logs)
    if min(k,r)<0:raise ValueError("negative budget")
    n,m=line.n,len(logs)
    live=global_masks(logs)
    largest=[line.names]*m
    rows=row_masks(line)
    for i in range(n):
        price=[[0]*m for _ in range(min(r,n-1)+1)]
        starts=sum(bit for (u,v),bit in line.bit.items() if u>=i)
        for j in range(i+1,n+1):
            e=line.bit[i,j]
            row=rows[j-1]&starts
            costs=[(g&row).bit_count() for g in live]
            new=[]
            for h,previous in enumerate(price):
                best=min(price[h-1]) if h else k+1
                new.append([min(k+1,min(x,best)+c) for x,c in zip(previous,costs)])
            price=new
            for name in range(m):
                if not e&live[name] and price[-1][name]<=k:
                    for who in range(m):
                        if who!=name:largest[who]&=~e
    return tuple(largest)


def clocks_full(line,logs):
    """Every visit may choose independently. At most one turn name may
    also be ignored. One bit per ignored-turn query, plus a no-loss bit."""
    checked(line,logs)
    live=global_masks(logs)
    m,n=len(logs),line.n
    tests=(1<<(len(line.edges)+1))-1
    result=[line.names]*m
    for start in range(n):
        forced=[0]*(n+1)
        forced[start]=tests
        for j in range(start+1,n+1):
            final=line.bit[start,j]
            all_last=tests
            for lost,g in enumerate(live):
                paths=0
                for i in range(start,j):
                    e=line.bit[i,j]
                    if e&g:paths|=forced[i]&~e
                all_last &= paths
                if paths|final!=tests:
                    for who in range(m):
                        if who!=lost:result[who] &= ~final
            forced[j]=all_last
    return tuple(result)


def answer(line,logs,word,live,ignored=0,rate=1,shift=0):
    checked(line,logs)
    if any(v<0 or v>len(logs) for v in word):raise ValueError("unknown source")
    mask=visible(row_masks(line),logs,word)
    return line.accepts(mask,live,ignored,rate,shift)


def as_logs(line,m,owners):
    """owners maps an interval to 0 for everyone or to a sole named source."""
    return tuple(sum(line.bit[e] for e,w in owners.items() if not w or w==i)
                 for i in range(1,m+1))


def witness(n,m,k,clocks):
    """A pair realizing the strict last increase in the switch allowance."""
    r=threshold(n,m,k,clocks)
    if r==0:raise ValueError("already saturated at zero changes")
    line=Line(n)
    z=lambda i:1+(i%2)
    if not clocks:
        j=n-1 if not k and m>n else n
        marks=list(range(1,m+1)) if not k and m<=n else [1,2]
        raw={(i-1,i):marks[(i-1)%len(marks)] for i in range(1,r+1)}
        target=(0,j)
        raw[target]=marks[r%len(marks)]
        if j<n:raw[n-1,n]=0
        available=[e for e in line.edges if e[1]<=j and e not in raw]
        assert k<=len(available)
        raw.update(dict.fromkeys(available[:k],0))
    else:
        target=0,n
        raw={target:z(n)}
        if k in (0,1,n-2):
            for i in range(1,n):
                raw[0,i]=0 if i<=k else z(i)
                raw[i,n]=0
        else:
            # 2 <= k <= n-3. Fixed paths through ticks 2,...,k+1.
            raw[0,1]=0
            for i in range(2,n):
                if i<=k+1:
                    raw[0,i]=0
                    raw[1,i]=z(i)
                    raw[i,k+2]=0
                else:raw[0,i]=z(i)
                raw[i,n]=0
    left=as_logs(line,m,raw)
    right=as_logs(line,m,{**raw,target:0})
    checked(line,left)
    checked(line,right)
    return left,right
