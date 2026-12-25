"""Specify the board by rotating binary words. No calls to the UI or Lean."""
import sys
from collections import Counter
from functools import lru_cache
if not __debug__: raise RuntimeError('checks require assertions')
def census(n):
    full = (1 << n) - 1
    book = {}
    for x in range(full+1):
        paired = (x >> 1) | ((x & 1) << (n-1))
        equal = full ^ x ^ paired
        if not equal:
            assert n%2 == 0
        if equal.bit_count() == 1:
            book[x] = (equal.bit_length(), 2*int(bool(x & equal)))
    if not n%2:
        assert not book
        return
    assert len(book) == 2*n
    assert Counter(book.values()) == Counter((i,r) for i in range(1,n+1) for r in (0,2))
    for x,(k,r) in book.items():
        sales = x.bit_count()
        assert 2*sales+1 == n+r
        assert 2*int(2*sales>n) == r
    for r in (0,2):
        group = [x for x in book if book[x][1]==r]
        assert len(group)==n
        for i in range(n):
            assert {x>>i&1 for x in group} == ({0,1} if n>=3 else {r//2})
    for i in range(n):
        assert any(x^(1<<i) in book and book[x][1] != book[x^(1<<i)][1] for x in book)
    # Two distinct histories can both survive only on a subset of the
    # coordinates where they agree. Test the largest such observation.
    for x in book:
        for y in book:
            if x>=y: continue
            common = full ^ x ^ y
            assert {book[z][1] for z in book if ((z^x)&common)==0} == {0,2}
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
    assert d == (2*n-1).bit_length()
    print(f'{n:2} {1<<n:9} {len(book):3} {d:2} {depth.cache_info().currsize:5}')
print(' n     words   ok  d  sets')
for n in range(1,22): census(n)
print('PASS all 4,194,302 binary words. Odd sizes rechecked for all pairs, all omitted stalls, every sound, every location and minimax cost.')
