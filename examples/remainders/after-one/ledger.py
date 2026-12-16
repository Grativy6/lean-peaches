"""December control for two matching reports. No live-agent inference."""
from itertools import product
from math import isqrt


def trials(n):
    return {d for d in range(2,isqrt(n)+1) if all(d%r for r in range(2,isqrt(d)+1))}


def assess(n,give):
    req=trials(n)
    assert n>=2 and all(n%d for d in req)
    names=tuple(sorted(give))
    def covers(group):
        return req<=set().union(*(give[i] for i in group))
    teams=[{v for v,flag in zip(names,flags,strict=True) if flag}
           for flags in product((False,True),repeat=len(names))]
    all_names=set(names)
    complete=[s for s in teams if covers(s)]
    first=[s for s in complete if not any(t<s for t in complete)]
    robust=all(covers(all_names-{i}) for i in names)
    separate=any(a.isdisjoint(b) for a in first for b in first)
    return robust,separate,sorted("".join(sorted(s)) for s in first)


def panel(n):
    # A name is a resolved arithmetic source, even if quoted by several reports.
    checks=sorted(trials(n))
    suppliers=[{"A","B"},{"A","C"},{"B","C"},{"A","B","C"}]
    total=fail=0
    for assignment in product(suppliers,repeat=len(checks)):
        gives={i:{d for d,src in zip(checks,assignment,strict=True) if i in src}
               for i in "ABC"}
        robust,separate,_=assess(n,gives)
        assert robust
        total+=1
        if not separate:
            assert n==29 and {frozenset(x) for x in assignment}==set(map(frozenset,suppliers[:3]))
            fail+=1
    return total,fail


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert trials(17)=={2,3} and trials(29)=={2,3,5}
    for name,origins in [("fresh",{"A":{2,3},"B":{2,3}}),
                         ("quoted",{"A":{2,3}}),
                         ("only 3 rechecked",{"A":{2,3},"B":{3}})]:
        print("17",name,assess(17,origins))
    possible={assess(17,{"A":{2,3},"B":set(fresh)})[1] for fresh in [(),(2,),(3,),(2,3)]}
    assert possible=={False,True}
    print("17 unknown source, both separation results are possible")
    print("29 overlapping checks",assess(29,{"A":{2,3},"B":{2,5},"C":{3,5}}))
    assert panel(17)==(16,0) and panel(29)==(64,6)
    print("Robust assignments and unsplittable cases on three named sources")
    print("17",panel(17),"29",panel(29))


if __name__=="__main__":
    main()
