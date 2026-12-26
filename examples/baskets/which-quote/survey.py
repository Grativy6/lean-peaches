"""Inventory small invoice-vs-quote disagreement matrices, including empty axes."""
from collections import Counter
from itertools import product,combinations

def first_conflict(t,rows):
    for k in range(t+1):
        for visible in combinations(range(t),k):
            mask=sum(1<<v for v in visible)
            if all(r&mask for r in rows):return k
    return None

def census(t,m):
    prices=Counter()
    for rows in product(range(1<<t),repeat=m):
        p=first_conflict(t,rows)
        prices[p]+=1
        if p is None:continue
        if p>min(m,t):raise ValueError('bound')
        disjoint=all((a&b)==0 for a,b in combinations(rows,2))
        if (p==m)!=disjoint:raise ValueError((rows,p,'overlap'))
    for k in range(max(m,t)+2):
        if any(p is not None and p>k for p in prices)!=(k<min(t,m)):
            raise ValueError((m,t,k))
    return prices

if __name__=='__main__':
    total=0
    for t in range(5):
        for m in range(5):
            dist=census(t,m)
            total+=sum(dist.values())
            print(f'{t} lines, {m} quotes: matched {dist[None]} | first conflict (0..{t})',
                  [dist[k] for k in range(t+1)])
    print(total,'labeled tables. Minimum false menu size and disjointness matched on the grid.')
    # Check all pairwise views with a mixture of one- and two-line discrepancies.
    for rows in [(1,2,4),(3,6,8),(3,4,8)]:
        print('disagreement masks',rows,'first exposing size',first_conflict(4,rows))
