"""Independent finite controls for address privacy. Python 3.11+ only."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
import json
import re
import sys


def all_messages():
    def sites(first):
        plan = tuple([first,28-first]*8)
        out = []
        cursor = 0
        for goal in (*plan,None):
            chosen = {}
            while True:
                digit = cursor % 17
                if digit != goal and digit not in chosen:
                    chosen[digit] = cursor
                if len(chosen)==17 or (len(chosen)==16 and digit==goal):
                    if goal is not None:
                        chosen[digit] = cursor
                    break
                cursor += 1
            out.append(chosen[13])
        return out
    left,right = sites(13),sites(15)
    classes=Counter()
    for prefix in product((13,15), repeat=16):
        w = prefix+(13,)
        flips = [i for i in range(1,17) if w[i-1] != w[i]]
        classes[(flips[-1] if flips else 0,len(flips))] += 1
    rows = Path(__file__).with_name("checks").joinpath("points.csv").read_text().splitlines()
    assert len(rows)==len(classes)==137
    a,b={},{}
    for index,row in enumerate(rows):
        z,r,f,u,v,x,y,p,q = map(int,row.split(","))
        assert index==z and (r,f) in classes
        assert classes[(r,f)] == (comb(r-1,f-1) if r else 1)
        assert [u,v,x,y]==[left[r],left[f],right[r],right[f]]
        assert a.setdefault((u,v),p)==p and b.setdefault((x,y),q)==q
    assert len(a)==45 and set(a.values())==set(range(45))
    assert len(b)==37 and set(b.values())==set(range(37))
    for factor, maxima in [(1,(6435,12870,17875)),(16,(2**64,24859869943085137920,2**65))]:
        full, early, late = Counter(), Counter(), Counter()
        for (r,f),mult in classes.items():
            mass = mult*factor**f
            full[r,f] += mass
            early[left[r],left[f]] += mass
            late[right[r],right[f]] += mass
        assert sum(full.values()) == (factor+1)**16
        assert tuple(max(c.values()) for c in (full,early,late)) == maxima
        print("Worst-case extra bits for",factor+1,"labels:",[(v-1).bit_length() for v in maxima])
    print(sum(classes.values()),"two-label messages, 137 clock pairs and 45 / 37 joint reports verified.")



@lru_cache(None)
def words(k, n):
    if n == 0:
        return ((),)
    return tuple(s + (x,) for s in words(k, n-1) for x in range(k) if not s or s[-1] != x)


def profiles(k, n):
    # Bounded compositions by direct enumeration on the small boards.
    return [p for p in product(range((n+1)//2+1), repeat=k) if sum(p) == n]


@lru_cache(None)
def ways(cap, k, n):
    # Inclusion-exclusion counts. No recurrence through the prefix rows.
    if not k:
        return int(n == 0)
    if n < 0:
        return 0
    return sum((-1)**j * comb(k, j) * comb(n-(cap+1)*j+k-1, k-1)
               for j in range(min(k, n//(cap+1)) + 1))


def rank(v):
    v = tuple(v)
    n = sum(v)
    cap = (n+1)//2
    z = 0
    for t, x in enumerate(v):
        z += sum(ways(cap, len(v)-1-t, n-j) for j in range(x))
        n -= x
    return z


def periodic(k, sequence):
    # Scan the infinite repeating label word. Finish each block the first
    # time all its labels have appeared and its final one is the desired exit.
    t, seen = 0, set()
    while True:
        seen.add(t % k)
        if len(seen) == k:
            if not sequence:
                return t+1
            if t % k == sequence[0]:
                sequence = sequence[1:]
                seen = {t % k}
        t += 1


def sample_cases():
    cases = []
    for k in range(4, 18):
        for n in range(1, 17):
            cap = (n+1)//2
            count = ways(cap, k, n)
            for number in sorted({0, min(17, count-1), count//2, count-1}):
                budget = []
                m, z = n, number
                for rem in range(k-1, -1, -1):
                    for x in range(min(cap, m)+1):
                        width = ways(cap, rem, m-x)
                        if z < width:
                            budget.append(n+1-x)
                            m -= x
                            break
                        z -= width
                assert m == z == 0 and len(budget) == k
                assert rank(n+1-x for x in budget) == number
                cases.append([k,n,number,count,budget])
    return cases


def check():
    all_messages()
    source = Path(__file__).with_name('Census.lean').read_text(encoding='utf8')
    rows = re.findall(r'holds 8 (\d+)\s+\[([0-9,]+)\]', source)
    assert len(rows) == 18
    for k, raw in rows:
        assert [int(x) for x in raw.split(',')] == [ways(8, int(k), j) for j in range(17)]
    assert ways(8, 17, 16) == 596_912_721 == comb(32,16) - 17*comb(23,16)
    assert 2**29 < ways(8,17,16) <= 2**30
    print('Inclusion-exclusion reproduced all 306 certified table entries.')
    plans, vectors = 0, 0
    for k in range(2, 6):
        for n in range(1, 9):
            group = {}
            worst = 0
            for s in words(k, n):
                plans += 1
                price = periodic(k, s)
                worst = max(worst, price)
                vec = tuple(s.count(i) for i in range(k))
                group[vec] = min(group.get(vec, price), price)
                if k >= 4:
                    reverse = periodic(k, s[::-1])
                    assert min(price, reverse) <= (n+2+(n-1)//2)*k-2
            assert worst == (2*n*(k-1)+k if k>=3 else n+3)
            if k >= 4:
                assert max(group.values()) == (n+2+(n-1)//2)*k-2
            allvec = profiles(k, n)
            assert sorted(group) == allvec
            assert len(allvec) == ways((n+1)//2, k, n)
            vectors += len(allvec)
            for idx, v in enumerate(allvec):
                assert rank(v) == idx
                assert sum(n+1-x for x in v) == (n+1)*(k-1)+1
    print('Exhaustive small cases:', plans, 'ordered plans in', vectors, 'distinct profiles.')
    # Search by scanning the cyclic reader for both possible orders.
    high = tuple([15,13]*8)
    hard = tuple((15-2*i)%17 for i in range(16))
    hp = [periodic(17, w) for w in (high, high[::-1])]
    assert min(hp) == 423
    assert periodic(17, hard) == 529
    assert 17+16*16 == 273
    assert Counter(high) == {13:8,15:8}
    print("Pair profile ID", rank((0,)*13+(8,0,8,0)))
    print('Alternating 15 and 13:', hp, 'slots. Ordered decreasing-by-two plan: 529 slots.')
    print('Profile numbering controls:', len(sample_cases()), 'small and large sample IDs.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    if sys.argv[1:] == ['browser']:
        print(json.dumps(sample_cases(), separators=(',',':')))
    else:
        check()
