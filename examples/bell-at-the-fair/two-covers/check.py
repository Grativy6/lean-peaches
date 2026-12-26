"""Build the ledgers from sales, before counting any covers. No Lean or Rocq calls."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError('Keep Python assertions enabled.')


def boards(n, ring):
    m = n if ring else n-1
    by_fault = {}
    for word in range(1 << n):
        # Adjacent equal bits are precisely the false pair totals.
        right = (word >> 1) | ((word & 1) << (n-1))
        equal = ~(right ^ word) & ((1 << m)-1)
        if equal and not equal & (equal-1):
            j = equal.bit_length()-1
            s = (word >> j) & 1
            assert (j,s) not in by_fault
            by_fault[j,s] = word
    assert set(by_fault)==set(product(range(m),range(2)))
    return by_fault


def tags(m, p):
    return [k for k in range(m) if p>>k&1]


def classify(n, m, book, s):
    full = (1 << n)-1
    counts = {0: None}
    for mask in range(1, 1<<m):
        js=tags(m,mask)
        possible = {book[j,s] for j in js}
        lo,hi=full,0
        for x in possible:
            lo &= x
            hi |= x
        forced=n-(hi^lo).bit_count()
        counts[mask]=forced
        assert (forced==n)==(len(js)==1)
        assert (forced==0)==any((b-a)%2 and (c-b)%2 for a,b,c in combinations(js,3))
        if len(js)==2:
            d=js[1]-js[0]
            assert forced==(d if d%2 else n-d)
    return counts


def no_bell(n,m,book):
    # One equally weighted event for every fault, amount and private bit.
    def report(j,r):
        return frozenset([j,(j+1)%m] if r else [j])
    tabs=[defaultdict(list) for _ in range(3)]
    for j,s,r in product(range(m),range(2),range(2)):
        a,b=report(j,r),report(j,(s+r)%2)
        for tab,key in zip(tabs,(a,b,(a,b))):
            tab[key].append(book[j,s])
    for t in tabs[:2]:
        for xs in t.values():
            for i in range(n):
                assert sum((x>>i)&1 for x in xs)*2==len(xs)
    if m>=3:
        assert all(len(set(xs))==1 for xs in tabs[2].values())
        assert len(tabs[2])==4*m
    return len(tabs[2])


def run(n,ring):
    m=n if ring else n-1
    by_fault=boards(n,ring)
    left=classify(n,m,by_fault,0)
    right=classify(n,m,by_fault,1)
    assert left==right
    joined=no_bell(n,m,by_fault)
    good=[x for x in left if left[x]==0]
    # Count every pair of individually private three-position sets, with
    # repetitions and ordering. This is a census, not a probability model.
    triple=[x for x in good if x.bit_count()==3]
    hist=Counter(left[p&q] for p,q in product(triple,repeat=2))
    assert sum(hist.values())==len(triple)**2
    assert (hist[n]>0)==(m>=5)
    if m<=10:
        assert any(left[p&q]==n for p,q in product(good,repeat=2))==(m>=5)
    if m>=5:
        assert left[7]==left[14]==left[28]==0
        assert left[7&14]==1 and left[7&28]==n
    print(f"{'Ring' if ring else 'Line':4} {n:2} {m:2} {len(good):7} {len(triple):5}",
          f"{hist[None]:6} {hist[0]:4} {sum(hist[i] for i in range(1,n)):6} {hist[n]:6} {joined:4}")
    if n==17 and ring:
        assert len(triple)==204 and comb(m,3)==680
        print('17-ring forced sales, ordered pairs including repeats:',
              ', '.join(f'{k}={v}' for k,v in sorted(hist.items(),key=lambda x:-1 if x[0] is None else x[0])))
    return 2*((1<<m)-1),len(triple)**2


if __name__=='__main__':
    print('Kind  n  m private triples empty open   some    all  silent-pairs')
    scopes=pairs=0
    for n in range(2,18):
        for ring in [False,True]:
            if ring and n%2==0:
                continue
            a,b=run(n,ring);scopes+=a;pairs+=b
    print('PASS',scopes,'nonempty single scopes with fixed amount.')
    print('PASS',pairs,'ordered pairs of private triples per amount across the layouts.')
    print('PASS all private subset pairs checked for the existence boundary through 10 signs.')
    print('PASS every binary word through 17 stalls on odd rings and all lines, including the silent rule.')
