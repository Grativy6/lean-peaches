"""Specify the board by reading adjacent bits on a line. No calls to the UI or Lean."""
import sys
from collections import Counter
from functools import lru_cache
if not __debug__: raise RuntimeError('checks require assertions')
def census(n):
    full = (1 << (n-1)) - 1
    book = {}
    for x in range(1<<n):
        equal = full & ~(x ^ (x >> 1))
        if equal.bit_count()==1:
            book[x]=(equal.bit_length(), 2*int(bool(equal & x)))
    assert Counter(book.values()) == Counter((k,r) for k in range(1,n) for r in [0,2])
    assert all((((x&1)==(x>>(n-1))) == (n%2==0)) for x in book)
    def settles(f):
        a,b=({f(x) for x in book if book[x][1]==r} for r in [0,2])
        return not a&b
    assert settles(int.bit_count) == settles(lambda x:2*x.bit_count()>n) == (n%2==1 or n==2)
    for x,(k,r) in book.items():
        assert 2*x.bit_count()+1 == n-1+r+(x&1)+(x>>(n-1))
    for i in range(1,n-1):
        assert any(x^(1<<i) in book and book[x][1] != book[x^(1<<i)][1] for x in book)
    assert settles(lambda x:x&(full-1)) == (n%2==1)
    assert settles(lambda x:x&full)
    assert settles(lambda x:x>>1)
    if n%2==1:
        groups=Counter(x&(full-1) for x in book)
        assert sorted(groups.values()) == [1]*(2*(n-3))+[2,2]
    # Minimax search over every next question. Optimise just the amount.
    @lru_cache(None)
    def depth(xs):
        if len({book[x][1] for x in xs})==1: return 0
        trials=[]
        for i in range(n):
            yes = tuple(x for x in xs if x>>i&1)
            no = tuple(x for x in xs if not x>>i&1)
            if yes and no: trials.append(1+max(depth(no),depth(yes)))
        return min(trials)
    d=depth(tuple(book))
    assert d == (2*(n-1-(n%2))-1).bit_length()
    print(f'{n:2} {1<<n:9} {len(book):3} {d:2} {depth.cache_info().currsize:5}')
print(' n     words   ok  d  sets')
for n in range(2,22): census(n)
print('PASS all 4,194,300 line ledgers. End law, aggregate, inner books, both endpoints, minimax search of every next question.')
