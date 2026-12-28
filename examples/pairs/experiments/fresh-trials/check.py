"""Literal 256-bit truth functions, disagreement sets and signed images."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from compare import run

S = [0,240,142,109,91,183,197,153,86,234,60]
T = [0,240,206,61,171,87,133,217,182,26,108]
BASE = [0,21,60,86,100,142,146,153,173,183,197,200,240,254]
ALL = (1 << 256) - 1
FULL = (1 << len(BASE)) - 1


def descriptions():
    bits = [sum((x >> i & 1) << x for x in range(256)) for i in range(8)]
    for i, select in enumerate(bits):
        actions = [0, ALL] + [a for j in range(8) if j != i for a in (bits[j], ALL ^ bits[j])]
        for off, on in product(actions, repeat=2):
            yield (select & on) | (~select & off)


def take(w, tests):
    return sum((w >> t & 1) << j for j, t in enumerate(tests))


def ties(vals):
    """Unordered pairs in each equality class."""
    sizes = Counter(vals)
    return sum(n * (n-1) // 2 for n in sizes.values())


def losses(table):
    # Group pairs by the exact set of trials on which they disagree.
    delta = [0] * (FULL + 1)
    sparse = defaultdict(list)
    for (a, u), (b, v) in combinations(table.items(), 2):
        gap = u ^ v
        delta[gap] += 1
        if gap.bit_count() <= 2:
            sparse[gap].append((a, b))
    assert not delta[0]
    prefix = delta.copy()
    for j in range(14):
        bit = 1 << j
        for m in range(FULL+1):
            if m & bit:
                prefix[m] += prefix[m ^ bit]
    for m in range(FULL+1):
        c = FULL ^ m
        yield (1, m, 0, 0, 0, 0, m.bit_count(), delta[m], prefix[m], delta[c], prefix[c],
               sum(delta[1 << j] for j in range(14) if m >> j & 1))
    for i, x in enumerate(BASE):
        # j=14 designates a single loss.
        for j in range(i+1, 15):
            other = BASE[j] if j < 14 else 256
            d = (1 << i) | ((1 << j) & FULL)
            unresolved = sorted((a, b) for m in sparse if m & d == m for a, b in sparse[m])
            assert len(unresolved) == prefix[d]
            gaps = [names[a] ^ names[b] for a, b in unresolved]
            for y in range(256):
                ways = ALL
                a = b = 2048
                count = 0
                for pair, g in zip(unresolved, gaps):
                    if (g >> y) & 1:
                        continue
                    if not count:
                        a, b = pair
                    count += 1
                    ways &= g
                yield (2 if j == 14 else 3, i, j, y, x, other,
                       len(gaps), count, a, b, ways.bit_count(), (ways & -ways).bit_length())


def permuted(panel, p):
    return [sum(((x >> src) & 1) << dest for dest, src in enumerate(p)) for x in panel]


def orbit(target, example=False):
    # Only shifts that actually touch a target require a nonempty mask.
    exact = [0] * (1 << len(target))
    witness = {}
    for p in permutations(range(8)):
        moved = permuted(BASE, p)
        hit = {}
        for j, z in enumerate(target):
            flag = 1 << j
            for x in moved:
                t = x ^ z
                hit[t] = hit.get(t, 0) | flag
        exact[0] += 256 - len(hit)
        for t, m in hit.items():
            exact[m] += 1
            if example and m not in witness:
                witness[m] = p, t
        if example and 0 not in witness and len(hit) < 256:
            witness[0] = p, next(i for i in range(256) if i not in hit)
    return exact, witness


def coverage(which, exact, fixed):
    assert all(n % fixed == 0 for n in exact)
    N = len(exact)
    counts = [n // fixed for n in exact]
    # best[m] is the size of the largest intersection available above m.
    best = [m.bit_count() if n else 0 for m, n in enumerate(counts)]
    for j in range(N.bit_length()-1):
        bit = 1 << j
        for m in range(N):
            if m & bit == 0:
                counts[m] += counts[m | bit]
                best[m] = max(best[m], best[m | bit])
    for m in range(N):
        yield (4, which, m, 0, 0, 0, m.bit_count(), exact[m], exact[m] // fixed,
               counts[m], best[m], int(counts[m] > 0))


names = list(descriptions())


def build():
    first = {}
    total = Counter(names)
    table = {}
    for label, w in enumerate(names):
        a = first.setdefault(w, label)
        table[a] = take(w, BASE)
        yield (0, label, label//256, label//16%16, label%16, 0, a, total[w],
               table[a], take(w, S), take(w, T), w.bit_count())
    yield from losses(table)
    results = [orbit(target)[0] for target in (S, T, BASE)]
    fixed = results[2][-1]
    for i, hits in enumerate(results):
        yield from coverage(i, hits, fixed)

def control(rows):
    assert len(rows) == 65792 and all(len(r) == 12 for r in rows)
    assert Counter(x[0] for x in rows) == {0:2048, 1:16384, 2:3584, 3:23296, 4:20480}
    desc, losses_, one, two, hits = ([x for x in rows if x[0] == i] for i in range(5))
    truth = [x for x in desc if x[1] == x[6]]
    sig = [x[8] for x in truth]
    assert len(truth) == len(set(sig)) == 1642
    assert losses_[FULL][8] == 1642*1641//2
    assert {r[1] for r in losses_ if r[8] == 0} == {0}
    for d in (0, 1, 6, 337, 4545, FULL):
        assert ties(x & ~d for x in sig) == losses_[d][8]
    print('PASS 2,048 names, 1,642 different functions. Deleting a row merges',
          sorted({r[6] for r in one}), 'pairs.')
    for k, i, j, y, x, z, before, after, a, b, count, low in one + two:
        assert after <= before
        if after:
            assert 0 <= a < b < 2048
            assert (names[a] >> y & 1) == (names[b] >> y & 1)
            assert 0 < (desc[a][8] ^ desc[b][8]) <= FULL
            assert (desc[a][8] ^ desc[b][8]) & ~((1<<i) | (1<<j)) == 0
        else:
            assert a == b == 2048
        if k == 2:
            assert (after == 0) == (x == y)
            if y == x:
                assert (count, low) == (256, 1)
            else:
                assert count and 0 < low <= x + 1
        else:
            assert (count, low) == ((1, x+z-y+1) if y in (x, z) else (0, 0))
    print('PASS all 3,584 one-loss and 23,296 two-loss first replacements, all 256 possible follow-ups.')
    backup = [sum(r[10]-1 for r in one if r[1] == i and r[3] != r[4]) // 2 for i in range(14)]
    assert backup == [5,17,7,5,41,7,17,5,41,5,7,41,7,41]
    assert len(set(take(w, BASE[1:]+[1,4]) for w in names)) == 1642
    assert len(set(take(w, BASE[1:]+[1,2]) for w in names)) < 1642
    print('PASS non-original pairs for each unavailable byte', backup, 'total', sum(backup))
    for s, forced in enumerate([1511, 1020, FULL]):
        part = [r for r in hits if r[1] == s]
        assert sum(r[7] for r in part) == 10321920 and part[0][9] == 2580480
        if s == 2:
            assert part[-1][7] == 4
            assert {r[6] for r in part if r[8]} == set(range(12)) | {14}
            assert sum(r[8] for r in part if r[6] == 11) == 2
            print('PASS 4 symmetries and exactly 2 other panels sharing eleven of the fourteen.')
            continue
        counts = [sum(r[11] for r in part if r[6] == h) for h in range(12)]
        assert counts == [1,11,55,165,208,95,31,8,1,0,0,0]
        assert all(not r[8] for r in part if r[6] == 7)
        assert part[forced][8:10] == (12,12) and not part[15][9]
        assert all(r[9] == 12 for r in part if r[6] == 7 and r[11])
        print('PASS suite', s, 'possible demands by size', counts, 'best mask', forced,
              '12 best designs, any successful seven force the eighth.')
    # An out-of-model rule defeats any finite class claim based on these trials.
    assert take(1 << 1, BASE) == take(0, BASE) and 1 not in BASE
    print('CONTROL the indicator of byte 1 and constant zero tie on all fourteen and differ on 1.')


card = dict(
    run='P11 × #001 · Fourteen from scratch', date='28 Dec 2026',
    question='Which of the old trials fit a fresh fourteen-run test, and can a lost run be replaced?',
    scope='Eight binary leads, a fixed deterministic two-read rule, one answer per trial. Compare functions, not hidden names. Try arbitrary byte repairs and every signed rewiring of one successful list.',
    python='Expand complete truth tables. Count exact disagreement sets, sum over deleted positions and intersect surviving demands. Generate only translations touching each target and count the rest separately.',
    rust='Reduce by essential inputs. Group names by trial answers and directly retest tied pairs. Sweep every translation of every permutation against three packed target tables. Enumerate submasks of actual hits.',
    shared='Same device grammar, trial lists, name order, set interpretation, unsigned bytes and group action. Neither reader assumes that other optimal designs have been excluded.',
    finding='At fourteen, one or two lost trials must be restored exactly. With one extra run, each lost byte has at least five alternatives. The displayed family has 2,580,480 sets. Twelve preserve eight of the original eleven. Preserving any feasible seven also preserves an eighth.',
    breakdown='65,792 rows. 2,048 names, 16,384 deletion masks, 3,584 one-loss and 23,296 two-loss repairs, 20,480 requested subsets across three targets.',
    limits='Paired proofs cover sufficiency, signed wiring, the one-loss rule and conditional lower transfer. Global optimality and completeness use the separate Rust and C++ searches plus the argument in SEARCH.md. No claim about noisy, stateful or unrestricted devices.',
    receipt='python3 -B check.py · CARD.md · inputs.json · python3 -B exhaust.py --second')


if __name__ == '__main__':
    run(__file__, card, build, control, 6)
