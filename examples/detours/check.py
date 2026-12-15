"""Finite reachability certificate. No input or third-party packages required.

A/B/C are sole suppliers. '*' has all three, '-' has none. An edge (i,j)
is controlled by the exclusion at its destination j. No other edges exist.
Run without -O so that Python checks each assertion.
"""
from itertools import product
from math import comb, prod

NAMES = 'ABC'


def sizes(u, t, r):
    return comb(u - 2, 2) + (u - 2)*t + u, u*r, t*r


def best(n):
    """Exact integer search over the three-hub family in README.md."""
    return max((2**b * 4**f * 5**g, u, t, r)
               for u in range(2, n - 5)
               for t in range(2, n - u - 3)
               for r in [n - u - t - 3]
               for b, f, g in [sizes(u, t, r)])


def make(u, t, r):
    assert u >= 2 and t >= 2 and r >= 1
    h = u+t
    n = h+3+r
    table = {}
    for i in range(h):
        if i < u:
            for j in range(i+1, h):
                table[i,j] = 'A' if min(j, u)-i <= 2 else '-A'
        table[i,h] = '-A' if i < u else 'A'
        table[i,h+1], table[i,h+2] = 'B', 'C'
        for j in range(h+3, n):
            table[i,j] = '-BC*' if i < u else '-ABC*'
    for a, who in enumerate(NAMES):
        for j in range(h+3, n):
            table[h+a,j] = who
    assert all(0 <= i < j < n for i,j in table)
    assert tuple(sum(len(d) == k for d in table.values()) for k in (2,4,5)) == sizes(u,t,r)
    return n, h, table


def reach(n, arcs, skip=None):
    # Bit i of seen[j] records a path of POSITIVE length from i to j.
    seen = [0]*n
    for i,j in arcs:  # sorted by increasing source
        if (i,j) != skip:
            seen[j] |= seen[i] | (1 << i)
    return seen


def old(n, table):
    """Sandwich every input between fixed and all-possible live arcs."""
    count = 0
    for who in '0ABC':
        live = sorted(e for e,d in table.items() if any(v not in ('-',who) for v in d))
        fixed = [e for e in live if len(table[e]) == 1]
        # Deleting an optional/absent edge leaves the entire fixed graph intact.
        for skip in [None, *fixed]:
            assert reach(n, fixed, skip) == reach(n, live, skip)
            count += 1
    return count


def probes(h, edge, alphabet):
    i,j = edge
    if j <= h:
        yield ('A', 'B', j, None)
    else:
        for end in ('ABC' if 'A' in alphabet else 'BC'):
            first = 'B' if end == 'A' else 'A'
            third, = set(NAMES) - {first,end}
            yield first, end, h+3, (h+NAMES.index(third), j)


def prove(n,h,table):
    """In the maximal graph, check that no alternate path can mask a probe."""
    cache = {}
    checks = 0
    for e, choices in table.items():
        if len(choices) == 1:
            continue
        i,j = e
        words = {c: [] for c in choices}
        for p in probes(h,e,choices):
            a,b,cut,skip = p
            assert a != b and 1 < cut <= j and skip != e
            assert skip is None or skip in table
            if p not in cache:
                # For each edge include it iff some symbol makes it live.
                incoming = [0]*n
                for x,y in sorted(table):
                    if (x,y) != skip and any(c not in ('-',a if y<cut else b) for c in table[x,y]):
                        incoming[y] |= 1 << x
                paths, indirect = [0]*n, [0]*n
                for y in range(n):
                    for x in range(y):
                        if (incoming[y] >> x) & 1:
                            indirect[y] |= paths[x]
                    paths[y] = incoming[y] | indirect[y]
                cache[p] = indirect
            assert not (cache[p][j] >> i) & 1
            for c in choices:
                words[c].append(c not in ('-',b))
            checks += 1
        assert len({tuple(w) for w in words.values()}) == len(choices)
    return checks


def exhaustive():
    """Use direct traversal on every log of the smallest instance."""
    n,h,table = make(2,2,1)
    seen = set()
    for word in product(*table.values()):
        log = dict(zip(table,word))
        bits = []
        for e,d in table.items():
            if len(d) == 1:
                continue
            for a,b,cut,skip in probes(h,e,d):
                arrived = {e[0]}
                for y in range(e[0]+1,e[1]+1):
                    if any((x,y) != skip and log.get((x,y), '-') not in
                           ('-',a if y<cut else b) for x in arrived):
                        arrived.add(y)
                bits.append(e[1] in arrived)
        seen.add(tuple(bits))
    assert len(seen) == 1600


def upper_check():
    """Four consecutive ticks. Shorter symbols are visible in the old report."""
    short = [(0,1),(0,2),(1,2),(1,3),(2,3)]
    def table(log, schedules):
        out = []
        for seq in schedules:
            live = sorted(e for e,v in log.items() if v not in ('-',seq[e[1]-1]))
            for loss in [None,*short,(0,3)]:
                out.append(reach(4,live,loss)[3] & 1)
        return bytes(out)
    old_words = [c*3 for c in '0ABC']
    new_words = [s for s in product('0ABC',repeat=3) if s[0]==s[1] or s[1]==s[2]]
    top = 0
    for row in product('-ABC*',repeat=5):
        groups = {}
        for v in '-ABC*':
            log = dict(zip(short,row))
            log[0,3] = v
            groups.setdefault(table(log,old_words),set()).add(table(log,new_words))
        top = max(top, max(map(len,groups.values())))
    assert top == 3
    return top


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Use normal Python with assertions enabled")
    exhaustive()
    print("Every one of the 1,600 small logs decoded.")
    print("Length three, 5^6 logs, maximum refinements:", upper_check())
    for N in (8,11,138):
        total,u,t,r = best(N)
        n,h,table = make(u,t,r)
        assert n == N and prod(map(len,table.values())) == total
        print("ticks", n, "split", (u,t,r), "counts", sizes(u,t,r),
              "bits", (total-1).bit_length(), "constant comparisons", old(n,table),
              "isolated answers", prove(n,h,table))
    assert (total-1).bit_length() == 12122
    upper = 3**(N-3) * 5**comb(N-3,2)
    assert (upper-1).bit_length() == 21216
    print("137 links, worst-case extra bits:", (total-1).bit_length(), "to", (upper-1).bit_length())
