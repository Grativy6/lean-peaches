"""Forget the pairing conjecture. Enumerate every adequate selector from the stars."""
from itertools import product
from collections import Counter

def options(n,i):
    pairs=[(1<<i)|(1<<j) for j in range(n) if j!=i]
    return [tuple(x for k,x in enumerate(pairs) if mask>>k&1) for mask in range(1<<(n-1))]

def matching_count(n):
    if n<=1:return 1
    return matching_count(n-1)+(n-1)*matching_count(n-2)

def scan(n):
    counts=Counter()
    alone=Counter()
    selection=0
    for packet in product(*(options(n,i) for i in range(n))):
        selection+=1
        identified=sum(packet.count(m)==1 for m in packet)
        alone[identified]+=1
        if not identified:counts[sum(map(len,packet))]+=1
    print(f'n={n} selectors={selection} hidden={sum(counts.values())} saved={dict(sorted(counts.items()))}')
    print('  selectors by number of exposed inputs',dict(sorted(alone.items())))
    if selection!=2**(n*(n-1)):raise ValueError('size')
    # Matchings with a unique isolated vertex would reveal it.
    expected=matching_count(n)
    if n%2:
        perfect=1
        for x in range(1,n,2):perfect*=x
        expected-=n*perfect
    if sum(counts.values())!=expected:raise ValueError('unexpected classification')
    if set(counts)!=set(range(0,n+1,2))-{n-1}:raise ValueError('unexpected costs')
    return counts

if __name__=='__main__':
    for n in range(3,6):scan(n)
    for plan in [[3,6,12,24,17],[3,3,12,12,0],[3,3,0,0,0]]:
        print('omitted masks',plan,'candidate counts',[plan.count(x) for x in plan])
