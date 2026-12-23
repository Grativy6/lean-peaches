"""Independent finite checks for The Quiet Room and Earn Two. Python 3, stdlib."""

from collections import defaultdict
from itertools import product


def bits(n):
    return product((False, True), repeat=n)


def silent_rooms():
    """Keep only worlds with no public speech. Group them by the protected record."""
    worlds = records = 0
    for n in range(1, 7):
        rooms = defaultdict(set)
        for willing in bits(n):
            for afraid in bits(n):
                worlds += 1
                public = tuple(w and not f for w, f in zip(willing, afraid))
                if not any(public):
                    rooms[willing].add(afraid)

        for willing in bits(n):
            records += 1
            speakers = {i for i, w in enumerate(willing) if w}
            compatible = rooms[willing]
            assert compatible == {
                f for f in bits(n) if speakers <= {i for i, x in enumerate(f) if x}
            }
            counts = {sum(f) for f in compatible}
            assert (0 in counts) == (not speakers)
            assert n in counts
            assert (counts == {n}) == (len(speakers) == n)
            mixed_possible = any(0 < k < n for k in counts)
            assert mixed_possible == (n > 1 and len(speakers) < n)
    print(f"Silent rooms: {worlds} worlds, {records} protected records checked")


def anonymous_reports():
    """Enumerate named reports before discarding identity. Passes cost no errors."""
    cases = intervals = separations = 0
    for n in range(1, 7):
        by_tally = defaultdict(set)
        for reports in product((True, False, None), repeat=n):
            tally = reports.count(True), reports.count(False), reports.count(None)
            for truth in bits(n):
                cases += 1
                wrong = sum(r != f for r, f in zip(reports, truth) if r is not None)
                by_tally[tally].add((wrong, sum(truth)))

        for e in range(n + 1):
            none, everyone = defaultdict(set), defaultdict(set)
            for (y, s, u), pairs in by_tally.items():
                intervals += 1
                assert y + s + u == n
                counts = {k for wrong, k in pairs if wrong <= e}
                lo, hi = max(0, y - e), n - max(0, s - e)
                assert counts == set(range(lo, hi + 1))
                assert (0 not in counts and n not in counts) == (y > e and s > e)
                if 0 in counts:
                    none[y + s].add((y, s, u))
                if n in counts:
                    everyone[y + s].add((y, s, u))

            for r in range(n + 1):
                separations += 1
                assert none[r] and everyone[r]
                assert none[r].isdisjoint(everyone[r]) == (r > 2 * e)
    print(f"Anonymous reports: {cases} truth/report pairs, {intervals} count intervals,"
          f" {separations} endpoint comparisons checked")


def unlabeled_cuts():
    """Each side is a set of occupied points. Swapping sides preserves the cut."""
    totals = []
    for n in range(7):
        active = frozenset(range(n))
        cuts = set()
        for mask in bits(n):
            left = frozenset(i for i in active if mask[i])
            right = active - left
            if left and right:
                cuts.add(frozenset((left, right)))
        assert (len(cuts) == 1) == (n == 2)
        totals.append(len(cuts))
    print(f"Unlabeled populated cuts for 0 through 6 points: {totals}")


def subsets(items):
    for mask in bits(len(items)):
        yield frozenset(x for x, keep in zip(items, mask) if keep)


def erasure():
    """Try every pair of source families and every protected set on 3 signals."""
    records = list(subsets(range(3)))
    families = list(subsets(records))
    cases = 0
    for protected in records:
        images = []
        for family in families:
            # Enumerate actual deliveries, including deletion of everything optional.
            seen = {out for ideal in family for out in records
                    if out <= ideal and ideal & protected <= out}
            projections = {ideal & protected for ideal in family}
            images.append((seen, projections))
        for (a, pa), (b, pb) in product(images, repeat=2):
            cases += 1
            assert a.isdisjoint(b) == pa.isdisjoint(pb)
    print(f"Erasure: {cases} source-family and protection comparisons checked")


def two_from_lamps():
    """All ordered panels of 3 lamps, including repeated and overlapping regions."""
    cases = impossible = forced = 0
    for n in range(5):
        sites = frozenset(range(n))
        worlds = list(subsets(sites))
        for panel in product(worlds, repeat=3):
            sizes = defaultdict(set)
            for world in worlds:
                reading = tuple(bool(world & lamp) for lamp in panel)
                sizes[reading].add(len(world))
            for reading in bits(3):
                cases += 1
                survivors = sites
                for lamp, lit in zip(panel, reading):
                    if not lit:
                        survivors = survivors - lamp
                witnesses = [lamp & survivors for lamp, lit in zip(panel, reading) if lit]
                consistent = all(witnesses)
                assert consistent == bool(sizes[reading])
                isolated = all({x} in witnesses for x in survivors)
                certificate = consistent and len(survivors) == 2 and isolated
                assert certificate == (sizes[reading] == {2})
                impossible += not consistent
                forced += certificate
    print(f"Three lamps: {cases} panel/reading pairs, {impossible} incompatible,"
          f" {forced} forcing exactly two")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    silent_rooms()
    anonymous_reports()
    unlabeled_cuts()
    erasure()
    two_from_lamps()
