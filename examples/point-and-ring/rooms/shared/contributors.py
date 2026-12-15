"""Four links, at least two named sources, each with a nonempty original log.

The receiver may withdraw any links, one whole source and one interval
name globally, together. This counts answer patterns. A rank need not
reconstruct ownership. Every query starts at the same original handoff.
"""
from bisect import bisect_right
from functools import lru_cache
from math import perm

CHANNELS = [(i, j) for i in range(1, 5) for j in range(i, 5)]
INSIDE = [sum(1 << j for j, (l, r) in enumerate(CHANNELS)
              if a <= l <= r <= b and (a, b) != (l, r))
          for a, b in CHANNELS]


def core(log):
    return sum(1 << i for i, shorter in enumerate(INSIDE)
               if log >> i & 1 and (log & shorter).bit_count() <= 1)


C = [core(log) for log in range(1024)]
MAX = {}
for raw, reduced in enumerate(C):
    MAX[reduced] = MAX.get(reduced, 0) | raw


def union(rows):
    value = 0
    for x in rows:
        value |= x
    return value


def projections(sources):
    """The overall answer and the list left when each source departs."""
    return C[union(sources)], tuple(C[union(sources[:i]+sources[i+1:])]
                                    for i in range(len(sources)))


def largest(full, children, spare):
    """One row per essential source and at most one redundant source."""
    views = children + (full,)*int(spare)
    if not children:
        return (full, full)
    if len(views) < 2:
        return None
    sources = []
    for i in range(len(views)):
        mask = MAX[full]
        for j, child in enumerate(views):
            if i != j:
                mask &= MAX[child]
        if not mask:
            return None
        sources.append(mask)
    return tuple(sources) if projections(sources) == (full, views) else None


@lru_cache(maxsize=1)
def blocks():
    """All proper single-departure lists are different and join in pairs to full."""
    def visit(full, picked, candidates):
        yield full, picked
        for i, child in enumerate(candidates):
            remaining = [x for x in candidates[i+1:] if C[x | child] == full]
            yield from visit(full, picked + (child,), remaining)
    eligible = []
    labels = sorted(set(C)-{0})
    for full in labels:
        smaller = [x for x in labels if x != full and C[full | x] == full]
        for y, chosen in visit(full, (), smaller):
            assert len(chosen) <= y.bit_count()
            if not chosen:
                eligible.append((y, chosen, True, True))
                continue
            exact = largest(y, chosen, False) is not None
            spare = largest(y, chosen, True) is not None
            if exact or spare:
                eligible.append((y, chosen, exact, spare))
    return eligible


class Labels:
    def __init__(self, count):
        if type(count) is not int or count < 2:
            raise ValueError("At least two nonempty contributors are required")
        self.count = count
        self.total = 0
        self.starts = {}
        for y, children, exact, spare in blocks():
            k = len(children)
            if k > count or not (exact if k == count else spare):
                continue
            self.starts[y, children] = self.total
            self.total += perm(count, k)
        self.keys = tuple(self.starts)
        self.offsets = tuple(self.starts.values())
        self.bits = (self.total-1).bit_length()

    def encode(self, sources):
        if len(sources) != self.count or any(type(x) is not int or not 1 <= x <= 1023
                                            for x in sources):
            raise ValueError("Use one nonempty ten-bit mask per source in roster order")
        full, left = projections(sources)
        active = sorted((v, i) for i, v in enumerate(left) if v != full)
        children = tuple(v for v, _ in active)
        rank = self.starts[full, children]
        roster = list(range(self.count))
        for i, (_, owner) in enumerate(active):
            rank += roster.index(owner) * perm(len(roster)-1,len(active)-i-1)
            roster.remove(owner)
        return rank

    def decode(self, label):
        if type(label) is not int or not 0 <= label < self.total:
            raise ValueError("Label outside this roster")
        i = bisect_right(self.offsets, label)-1
        rank = label-self.offsets[i]
        full, children = self.keys[i]
        left = [full]*self.count
        roster = list(range(self.count))
        for j, child in enumerate(children):
            position, rank = divmod(rank, perm(len(roster)-1, len(children)-j-1))
            left[roster.pop(position)] = child
        return full, tuple(left)

    def answer(self, label, kept, departed=None, ignored=None):
        """Link numbers start at 1. Source positions start at 0."""
        full, left = self.decode(label)
        if departed is not None and not (type(departed) is int and 0 <= departed < self.count):
            raise ValueError("Unknown source position")
        if ignored is not None and ignored not in CHANNELS:
            raise ValueError("Unknown interval")
        if any(type(x) is not int or not 1 <= x <= 4 for x in kept):
            raise ValueError("Unknown link")
        visible = full if departed is None else left[departed]
        return any(visible >> i & 1 and (a,b) != ignored and
                   all(j in kept for j in range(a,b+1)) for i,(a,b) in enumerate(CHANNELS))


if __name__ == "__main__":
    for count in [2,3,4,5,6,17,137]:
        table = Labels(count)
        print(count, "sources,", table.total, "answer profiles,", table.bits, "bits")
    two = Labels(2)
    for record in ([3, 8], [3, 12]):
        label = two.encode(record)
        print("Original masks",record,"pooled",core(union(record)),"label",label,
              "after source 0 leaves and link 4 is lost",two.answer(label,[1,2,3],0))
