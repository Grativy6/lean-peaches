"""Read all the answers directly in two small uncertain-source problems."""
from itertools import combinations, product


def price(values, supports):
    """All smallest sets working after each withdrawal, including no withdrawal."""
    full = frozenset(range(len(values)))
    # Above the maximum, a reading is its own remainder.
    def verdict(rows, m):
        answers = {values[i] % m for i in rows}
        return "empty" if not answers else answers.pop() if len(answers)==1 else "open"
    def ok(rows):
        return all(verdict(rows-gone,m)==verdict(full-gone,m)
                   for gone in supports for m in range(1,max(values)+2))
    for size in range(len(values)+1):
        winners = [tuple(i+1 for i in chosen) for chosen in combinations(sorted(full),size)
                   if ok(set(chosen))]
        if winners:
            return winners
    raise AssertionError("All cards must work")


def losses(labels):
    return [set(), *[{i for i,a in enumerate(labels) if a==b} for b in sorted(set(labels))]]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    v = (0,0,1,1,3)
    separate, shared = losses((1,2,3,4,5)), losses((1,1,3,4,5))
    assert price(v,separate)==[(1,2,3,4)]
    assert price(v,shared)==[(1,3,4,5),(2,3,4,5)]
    assert price(v,separate+shared)==[(1,2,3,4,5)]
    print("One uncertain pair. Fixed minima 4, joint minimum 5.")
    for n in range(2,9):
        v = (0,0)+(1,)*n
        families = {r:set() for r in range(1,n//2+1)}
        seen = 0
        # Fix the first one in group 2 to avoid renaming the same split.
        for labels in product((2,3),repeat=n-1):
            if 3 not in labels:
                continue
            parts = losses((0,1,2,*labels))
            assert len(price(v,parts)[0])==4
            smallest = min(labels.count(2)+1,labels.count(3))
            for r,family in families.items():
                if r <= smallest:
                    family.update(map(frozenset,parts))
            seen += 1
        assert seen==2**(n-1)-1
        for r,family in families.items():
            assert family
            winners = price(v,family)
            assert len(winners[0])==n+3-r
            assert all(t[:2]==(1,2) for t in winners)
            assert len(winners)==len(list(combinations(range(n),r-1)))
        print(n,"ones,",seen,"splits. Each costs 4. Common minima by supplier floor",
              [n+3-r for r in families])
