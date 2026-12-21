"""Numerical control. The general claim is in ShortTrack.sufficient."""
from itertools import combinations
from random import Random

def test(items):
    xs=sorted(items)
    assert len(xs)==16 and max(xs.count(i) for i in xs)<=8
    order=[xs[j+shift] for j in reversed(range(8)) for shift in [0,8]]
    assert all(a!=b for a,b in zip(order,order[1:]))
    # Direct label string. Independently scan for the earliest possible cuts.
    word = list(range(1,17)) + (list(range(17))*2+list(range(1,16)))*7
    word += list(range(17))*2 + list(range(1,16)) + [0]
    assert len(word)==409
    pos=0
    for end in order+[None]:
        seen=set()
        while True:
            seen.add(word[pos])
            if len(seen)==17 and (end is None or word[pos]==end):
                break
            pos+=1
    return pos+1


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Use assertions")
    rng=Random(409)
    trials=[[a,b]*8 for a,b in combinations(range(17),2)]
    trials.extend([[v for v in range(17) if v!=a] for a in range(17)])
    while len(trials)<10000:
        v=[rng.randrange(17) for _ in range(16)]
        if max(v.count(a) for a in set(v))<=8:
            trials.append(v)
    result=[test(v) for v in trials]
    print("Direct 409-slot scan passed",len(result),"trials, including all 136 alternating pairs.")
    print("Largest used length in this scan",max(result))
