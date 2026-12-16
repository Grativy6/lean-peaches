"""Finite control for Pascal row 210. Only the names of common prime divisors matter."""
import argparse
import json
from math import comb,gcd,isqrt

ALL = tuple(p for p in range(2,211) if all(p%d for d in range(2,isqrt(p)+1)))
COLUMNS = {i:comb(210,i) for i in range(1,106)}
HITS = {p:frozenset(i for i,x in COLUMNS.items() if x%p==0) for p in ALL}
MAXIMAL = tuple(p for p in ALL if not any(HITS[p]<v for v in HITS.values()))


def labels(mask):
    return tuple(p for i,p in enumerate(ALL) if mask>>i&1)


def signature(g):
    return sum(1<<i for i,p in enumerate(ALL) if g%p==0)


def board():
    # Each loss adds a chosen column. Label p survives exactly if every
    # chosen entry is divisible by p. All reports carry value 1, so the
    # only question is whether any report still exists.
    rows = [[[str(i) for i in COLUMNS if i not in HITS[p]]] for p in MAXIMAL]
    return {"values":[1]*len(rows),"stories":{"210":rows}}


def minimal(pool):
    result = []
    for q in sorted(pool,key=lambda x:(x.bit_count(),x)):
        if not any((m&q)==m for m in result):
            result.append(q)
    return result


def smallest_lists(tests):
    # Start with no requirements. Extend each partial transversal by one
    # member of a newly missed set, then delete strict supersets.
    family = [0]
    for need in minimal(tests):
        next_family = set()
        options = [1<<i for i in range(len(ALL)) if need>>i&1]
        for old in family:
            if old & need:
                next_family.add(old)
            else:
                next_family.update(old|p for p in options)
        family = minimal(next_family)
    n = family[0].bit_count()
    return [row for row in family if row.bit_count()==n]


def check():
    assert len(ALL)==46
    assert MAXIMAL==(2,3,5,7,11,13,19,23,29,41,67,103,199)
    assert all(any(s<=HITS[p] for p in MAXIMAL) for s in HITS.values())
    full = signature(0)
    base = signature(0) & sum(1<<i for i,p in enumerate(ALL) if p in MAXIMAL)
    seen = {full:()}
    frontier = [full]
    chain = {0:1}
    preferred = {0:[]}
    patterns = [(signature(x),i) for i,x in COLUMNS.items()]
    for k in range(7):
        if k:
            nxt = []
            for old in frontier:
                for mask,i in patterns:
                    result = old & mask
                    if result not in seen:
                        seen[result] = (*seen[old],i)
                        nxt.append(result)
            frontier = nxt
        # Check a shortest representative against the actual integer gcd.
        for result in frontier:
            g = gcd(*(COLUMNS[i] for i in seen[result]))
            assert result==signature(g) and (g==1)==(result==0)
        winners = smallest_lists(key for key in seen if key)
        price = winners[0].bit_count()
        assert price==(1,2,3,6,10,12,13)[k]
        assert len(winners)==(46,9,2,1,7,9,1)[k]
        assert any(w&base==w for w in winners)
        assert all(all(need&w for need in seen if need) for w in winners)
        next_count = {}
        example = {}
        for w in winners:
            previous = [u for u in chain if u&w==u]
            if not previous:
                continue
            next_count[w] = sum(chain[u] for u in previous)
            example[w] = preferred[previous[0]]+[labels(w)]
        chain,preferred = next_count,example
        assert len(chain)==(46,9,2,1,1,9,1)[k]
        print(k,"columns or fewer,",len(seen),"full signatures, minimum",price,
              "optimal lists",len(winners),"growing chains",sum(chain.values()))
        if k==4:
            assert all({41}<=set(labels(w)) for w in chain)
    assert sum(chain.values())==36 and list(chain)==[base]
    print("One nested choice through six:",preferred[base])
    print("The final list suffices for all later lengths by support containment.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--board",action="store_true",help="Export the 13 maximal labels to routes.py")
    p.add_argument("--names",action="store_true",help="Map one-based row IDs to primes")
    args=p.parse_args()
    if args.board and args.names:
        p.error("Choose one output")
    if args.board:
        print(json.dumps(board()))
    elif args.names:
        print(dict(enumerate(MAXIMAL,1)))
    elif not __debug__:
        p.error("Enable assertions")
    else:
        check()
