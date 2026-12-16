"""Check supplier groupings directly or export the paired-prime example to CLEAN."""
import argparse
from itertools import combinations
import json
from math import prod,gcd


def subsets(names):
    for n in range(len(names)+1):
        yield from map(frozenset,combinations(sorted(names),n))


def groupings(names):
    """Every partial partition, allowing suppliers outside any route."""
    if not names:
        yield frozenset()
        return
    x,*tail = names
    for groups in groupings(tail):
        yield groups
        yield groups | {frozenset({x})}
        for team in groups:
            yield (groups-{team}) | {team|{x}}


def hit(groups,gone):
    return all(group & gone for group in groups)


def verify():
    names = (2,3,5,7,11)
    groups = list(groupings(names))
    assert len(groups)==len(set(groups))==203
    losses = list(subsets(names))
    answers = []
    swaps = 0
    for g in groups:
        column = [hit(g,d) for d in losses]
        assert column==[all(gcd(prod(t),prod(d))!=1 for t in g) for d in losses]
        answers.append(column)
        first = losses[column.index(True)]
        assert len(first)==len(g)
        for cut in losses:
            if len(cut)!=len(g) or not hit(g,cut):
                continue
            for x in cut:
                inferred = set()
                for y in names:
                    if hit(g,(cut-{x})|{y}):
                        inferred.add(y)
                    swaps+=1
                assert inferred==next(q for q in g if x in q)
    for i,j in combinations(range(len(groups)),2):
        first = next(d for d,a,b in zip(losses,answers[i],answers[j],strict=True) if a!=b)
        assert len(first)==min(len(groups[i]),len(groups[j]))
    print(len(groups),"disjoint families,",len(groups)*(len(groups)-1)//2,
          "comparisons,",swaps,"one-name swaps")


def example():
    # Row 1 gives a permanent reference, 0. Other rows carry 1.
    return {"values":[0,1,1,1],"stories":{"pairings":[[[]],
             [["2","3"],["5","7"]],[["2","5"],["3","7"]],[["2","7"],["3","5"]]]}}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--example",action="store_true",help="Emit input for routes.py")
    if p.parse_args().example:
        print(json.dumps(example()))
    else:
        if not __debug__:
            p.error("Enable assertions")
        verify()
