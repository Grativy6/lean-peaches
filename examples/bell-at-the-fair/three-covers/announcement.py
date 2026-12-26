"""What if the spectator is told the deal is one of the 42?"""
from collections import Counter, defaultdict
from itertools import combinations, product
from check import ledgers

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def worlds(book, s, mask):
    return [book[j,s] for j in range(7) if mask>>j & 1]


def forced(rows):
    assert rows
    return sum(len({row>>i & 1 for row in rows}) == 1 for i in range(7))


def census(s):
    book=ledgers(7,True)
    open_masks={m for m in range(1,128) if forced(worlds(book,s,m))==0}
    winners={}
    for a,b,c in product(sorted(open_masks),repeat=3):
        if not {a&b,b&c,c&a} <= open_masks:
            continue
        joint=worlds(book,s,a&b&c)
        if len(joint)==1:
            winners[a,b,c]=joint[0]
    assert len(winners)==42
    for width in range(4):
        for visits in combinations(range(3),width):
            allowed=defaultdict(set)
            for triple,row in winners.items():
                allowed[tuple(triple[i] for i in visits)].add(row)
            actual=Counter(forced(rows) for rows in allowed.values())
            print(f'correction {2*s}, visits {visits}, distinct reports {len(allowed)}. Forced sales: {dict(sorted(actual.items()))}')
            assert actual==[{0:1},{3:7},{5:14,7:14},{7:42}][width]


if __name__=='__main__':
    census(0)
    census(1)
    print("PASS compare the same observed covers before and after restricting the observer's scope.")
