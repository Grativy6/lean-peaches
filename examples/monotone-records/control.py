"""Independent finite game for the writer. Only Python's standard library.

For each observed word, keep *all* possible positions B. Test each
writer address i in B against the next request that an adversary
could choose. Remove states from which some such request has no
surviving reply. No implementation of Lean's simulation table here.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys

ALPHABET = '012'


def canonical(limit, letters):
    # Give previously unseen symbols names in order of first occurrence.
    def more(w, used):
        yield w
        if len(w) < limit:
            for n in range(min(letters, used + 1)):
                yield from more(w + str(n), max(used, n + 1))
    return more('', 0)


def cases():
    tracks = set(canonical(6, 3)) | set(canonical(7, 2))
    full = {(w, s, j) for w in tracks for s in (0, 1) for j in range(len(w) + 1)}
    full.update((w, s, 2) for w in canonical(9, 2) for s in (0, 1))
    # The sharp binary examples, extra padding, and their nearest safe strides.
    for j in range(2, 8):
        x = '01' + '0' * (2*j) + '101'
        for w in (x, x[:-1], x+'0'):
            full.update((w, s, z) for s in (0, 1) for z in (j, j+1))
    full.update((w, s, j) for w in ('0102', '01012', '010012', '101002',
                                     '010000101', '01001111010', '01020102010201020')
                for s in (0, 1) for j in (0, 1, 2, 3, 4, 5, 6, 7, 25))
    return sorted(full, key=lambda t: (len(t[0]), *t))


def line(case):
    return '|'.join(map(str, case))


def game(w, frozen, stride):
    n = len(w)
    @lru_cache(None)
    def dest(i, a):
        if frozen and w[i] == a:
            return frozenset([i])
        return frozenset(j for j in range(i, min(n, i+stride+1)) if w[j] == a)

    start = {frozenset([i]) for i in range(n)}
    pending = list(start)
    groups = {}
    while pending:
        b = pending.pop()
        if b in groups:
            continue
        choices = {}
        for a in ALPHABET:
            group = frozenset().union(*(dest(i, a) for i in b))
            if group:
                choices[a] = group
                pending.append(group)
        groups[b] = choices
    playable = {(i, b) for b in groups for i in b}
    while True:
        remove = {(i, b) for i, b in playable if any(
            all((j, after) not in playable for j in dest(i, a))
            for a, after in groups[b].items()
        )}
        if not remove:
            break
        playable.difference_update(remove)
    flags = ''.join('1' if (i, frozenset([i])) in playable else '0' for i in range(n))
    return flags, dest, playable, groups


def verify_policy(case, plan):
    w, s, j = case
    flags, dest, playable, groups = game(w, s, j)
    status, marks, encoded = plan
    moves = encoded.split(',') if encoded else []
    assert flags == marks and len(moves) == 3*len(w), (case, flags, plan)
    assert status == ('N' if flags.startswith('0') else 'Y'), (case, status, flags)
    for i, good in enumerate(flags):
        for a in ALPHABET:
            cell = moves[3*i+int(a)]
            if good == '0' or not dest(i, a):
                assert cell == '-', (case, i, a, cell)
            else:
                assert int(cell) in dest(i, a), (case, i, a, cell)
    # Also follow the actual choices against all future requests until
    # the reachable state set closes. Every flagged address is a start.
    queue = [(i, frozenset([i])) for i, bit in enumerate(flags) if bit == '1']
    seen = set()
    while queue:
        i, group = queue.pop()
        if (i, group) in seen:
            continue
        assert (i, group) in playable, (case, i, group)
        seen.add((i, group))
        for a, after in groups[group].items():
            cell = moves[3*i+int(a)]
            assert cell != '-' and int(cell) in dest(i, a), (case, i, a)
            queue.append((int(cell), after))
    return len(seen)


def compare(path):
    lines = Path(path).read_text(encoding='utf8').splitlines()
    expected = cases()
    assert len(lines) == len(expected)
    outcomes = Counter()
    seen = 0
    for case, row in zip(expected, lines, strict=True):
        fields = row.split('|')
        assert len(fields) == 6 and row.startswith(line(case) + '|')
        seen += verify_policy(case, fields[3:])
        outcomes[fields[3]] += 1
    print('Independent game matched', len(expected), 'instances,',
          outcomes['Y'], 'positive and', outcomes['N'], 'negative.')
    print('Visited', seen, 'address and history-set pairs under the supplied policies.')


def horizon():
    # Exact full-information viability of the first move, from right to left.
    def starts(w, j, xs):
        final = set(range(len(w)))
        for a in reversed(xs[1:]):
            final = {i for i in range(len(w))
                     if any(w[k] == a and k in final for k in range(i, min(i+j+1, len(w))))}
        return [i for i in range(min(len(w), j+1)) if w[i] == xs[0] and i in final]

    count = 0
    for j in range(2, 11):
        w = '01' + '0' * (2*j) + '101'
        for d in (0, 1, 2, 4, 17, 42, 128, 1024):
            prefix = '00' + '1' * (d+1)
            slow = starts(w, j, prefix + '00101')
            fast = starts(w, j, prefix + '01111')
            assert slow == [0] and fast == list(range(2, j+1))
            count += 1
    print('Disjoint first moves confirmed on', count, 'equal-length pairs.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    if sys.argv[1:] == ['cases']:
        print('\n'.join(line(t) for t in cases()))
    elif len(sys.argv) == 2:
        compare(sys.argv[1])
    else:
        horizon()
