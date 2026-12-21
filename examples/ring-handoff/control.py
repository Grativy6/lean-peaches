"""An independent finite check over binary rings. Use Python 3.11 or later.

The input is written with the terminal mark first. Rotations here
are big-endian integers. This code never calls the Lean picker.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, gcd
from pathlib import Path
import json
import sys


def positions(number, h):
    """Active addresses and the integer views beginning at each of them."""
    top = 1 << (h-1)
    ones = (top << 1)-1
    result = []
    for i in range(h):
        if number & top:
            result.append((i, number))
        number = ((number << 1) & ones) | (number >> (h-1))
    return result


def info(value, h):
    v = positions(value,h)
    best = min(y for i,y in v)
    return [i for i,y in v if y == best]


def solve_sets(h, orbit_options):
    # The chosen mark could be the origin. The position immediately
    # before a changed origin cannot itself precede a hold. The test
    # tries every possible image of a public-count decoder in size order.
    if not orbit_options:
        return 0
    for extra in range(h-1):
        for offsets in combinations(range(1,h-1),extra):
            available = 1 + sum(1 << j for j in offsets)
            if all(any(not(bits & ~available) for bits in choices) for choices in orbit_options):
                return 1+extra
    raise AssertionError('No decoder even with all offsets')


def selection_for_one_orbit(active, h):
    starts = set(i for i,_ in active)
    return [sum(1 << ((i-j)%h) for j in starts)
            for i in starts if (i+1)%h not in starts]


def census(h, brute):
    top = 1 << (h-1)
    done = bytearray(top)
    words, bad, groups, worst, used = (Counter() for _ in range(5))
    counts = defaultdict(Counter)
    options = defaultdict(list)
    for x in range(top, 2*top-1):
        if done[x-top]:
            continue
        active = positions(x,h)
        f = len(active)
        versions = set(a for j,a in active)
        copies = len(versions)
        ties = f // copies
        assert f == ties*copies
        for y in versions:
            done[y-top]=1
        winning = min(versions)
        # A minimum starting with 1 must continue with 0 on a mixed ring.
        assert winning & (top>>1) == 0
        answers = {j for j,a in active if a == winning}
        assert len(answers)==ties
        starts = {j for j,_ in active}
        assert not any((j+1)%h in starts for j in answers)
        shifts = set()
        by_version = {}
        for origin,rotated in active:
            offsets = tuple(sorted((j-origin)%h for j in answers))
            assert offsets == by_version.setdefault(rotated,offsets)
            assert all(v<h-(h-1)//f for v in offsets)
            if ties == 1:
                shifts.update(offsets)
                assert ((rotated << offsets[0]) & (2*top-1)) | (rotated >> (h-offsets[0])) == winning
        if brute and ties==1:
            options[f].append(selection_for_one_orbit(active,h))
        words[f]+=copies
        groups[f]+=1
        bad[f]+=copies*(ties>1)
        worst[f]=max(worst[f],ties)
        counts[f][ties]+=copies
        for z in shifts:
            used[f] |= 1<<z
    assert sum(done)==top-1
    data=[]
    for f in range(1,h):
        assert words[f]==comb(h-1,f-1)
        assert worst[f]==gcd(h,f)
        assert (bad[f]==0)==(gcd(h,f)==1)
        price = None
        if not bad[f]:
            price = used[f].bit_count()
            assert price==h-(h-1)//f
            if brute:
                assert solve_sets(h,options[f])==price
        data.append(dict(f=f,words=words[f],classes=groups[f],ambiguous=bad[f],
                         ties=worst[f],price=price,counts=dict(counts[f])))
    return dict(h=h,words=sum(words.values()),classes=sum(groups.values()),
                ambiguous=sum(bad.values()),brute=brute,rows=data)


def sample():
    # Coordinates in the file start at chronological gap 1.
    from random import Random
    rng=Random(19)
    for h in range(2,20):
        high=(1 << h)-1
        if h<=10:
            codes=range(1 << (h-1),high+1)
        else:
            codes=set(high^(1<<j) for j in range(h-1)) | {1 << (h-1), high}
            codes.update(rng.randrange(1 << (h-1),high) for _ in range(21))
            codes.update(int(('1'+'0'*(d-1))*(h//d),2) for d in range(2,h) if h%d==0)
            codes=sorted(codes)
        for c in codes:
            sequence=f'{c:0{h}b}'
            yield sequence[1:]+sequence[0]


def compare(path):
    expected=list(sample())
    actual=Path(path).read_text(encoding='utf8').splitlines()
    assert len(actual)==len(expected)
    for s,row in zip(expected,actual,strict=True):
        v=int(s[-1]+s[:-1],2)
        ties=[] if '0' not in s else info(v,len(s))
        answer=str(ties[0]) if len(ties)==1 else '-'
        expect='|'.join([s,str(s.count('1')),answer,','.join(map(str,ties))])
        assert row==expect,(row,expect)
    print('Lean executable agreed on',len(actual),'chronological words including constant controls.')


def control():
    records=[census(h,h<=12) for h in range(2,20)]
    for v in records:
        h=v['h']
        first = 1 << (h-1)
        # All possible terminal-true words, omitting the all-change word.
        words=range(first,2*first-1)
        for n in {max(h-3,0), h-2, h-1}:
            count=len({(w-first)>>(h-1-n) for w in words})
            assert count==2**n-int(n==h-1)
        if h>=16:
            print(h,v['words'],'rooted mixed words,',v['classes'],'rings,',
                  v['ambiguous'],'ambiguous words')
    print('Complete rooted word count:',sum(x['words'] for x in records))
    print('Brute-force minimum message counts checked on',
          sum(r['price'] is not None for v in records if v['brute'] for r in v['rows']),
          'length/count pairs through length 12.')
    return records


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    if sys.argv[1:]==['--sample']:
        print('\n'.join(sample()))
        sys.exit()
    if len(sys.argv)==3 and sys.argv[1]=='--compare':
        compare(sys.argv[2])
        sys.exit()
    rows = control()
    if sys.argv[1:] == ['--emit']:
        print(json.dumps(rows,separators=(',',':')))
    else:
        assert json.loads(Path(__file__).with_name('census.json').read_text()) == json.loads(json.dumps(rows))
        print('Saved census matches.')
