"""Enumerate every actual view, then compare the smallest loss with a one-line completion."""
from itertools import product
from collections import Counter

def partitions(n):
    if not n:
        yield ()
        return
    for p in partitions(n-1):
        for j in range(max(p,default=-1)+2):yield p+(j,)


def prices(t,h,rows,g):
    n=len(rows)
    best=[None]*(1<<n)
    for private in product(range(1<<h),repeat=max(g,default=-1)+1):
        grid=[x|(private[j]<<t) for x,j in zip(rows,g)]
        for v in range(1<<(t+h)):
            live=sum(1<<i for i,x in enumerate(grid) if not x&v)
            if not live:continue
            for copy in range(1<<n):
                if not live&copy:
                    k=v.bit_count()
                    if best[copy] is None or best[copy]>k:best[copy]=k
    return best

def folded(t,rows,g,copy):
    ans=None
    for i,x in enumerate(rows):
        if copy>>i&1:continue
        diffs=[(y&~x)|(int(g[i]!=g[j])<<t) for j,y in enumerate(rows) if copy>>j&1]
        for v in range(1<<(t+1)):
            if all(y&v for y in diffs):
                if ans is None or v.bit_count()<ans:ans=v.bit_count()
    return ans

def survey():
    cases=Counter()
    total=0
    for m in range(5):
        for t in range(3):
            for g in partitions(m):
                for rows in product(range(1<<t),repeat=m):
                    predicted=[folded(t,rows,g,k) for k in range(1<<m)]
                    for h in (1,2) if t*m<=5 else (1,):
                        got=prices(t,h,rows,g)
                        if got!=predicted:raise ValueError((m,g,t,h,rows))
                        for k,cost in enumerate(got):
                            if cost is not None and cost>min(k.bit_count(),t+1):raise ValueError('bound')
                        cases.update(got)
                        total+=1
    print('PASS',total,'instances with',sum(cases.values()),'proposed copies. Shortest loss frequencies',dict(cases))
    for g in [(0,0,0,0),(0,0,1,0)]:
        print('visible prices 10, 01, 00, 00. Keep first three. Groups',g,'cost',prices(2,2,[1,2,0,0],g)[7])
if __name__=='__main__':survey()
