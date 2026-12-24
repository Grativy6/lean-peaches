"""Exhaustive check for AUDIT.md. Run with Python 3.9+ and no dependencies.

The adaptive solver scores every terminal state by enumerating bijections.
It does not call the interval formula or assume the proposed optimal strategy.
"""
from functools import lru_cache
from itertools import combinations, permutations
from operator import itemgetter

MAX_N = 5


def words(n):
    for places in combinations(range(2 * n), n):
        yield "".join("P" if i in places else "E" for i in range(2 * n))


@lru_cache(None)
def worlds(word):
    """All full oracles (mate of each event ID) and their actual P-first counts."""
    es = [i for i, event in enumerate(word) if event == "E"]
    ps = [i for i, event in enumerate(word) if event == "P"]
    out = []
    for order in permutations(ps):
        mate = [-1] * len(word)
        total = 0
        for e, p in zip(es, order):
            mate[e], mate[p] = p, e
            total += p < e
        out.append((tuple(mate), total))
    return out


@lru_cache(None)
def adaptive(word, budget):
    """Min over next event, max over possible mates, then recurse.

    A discovered pair contributes a known constant to all surviving totals.
    Deleting it preserves order and leaves all bijections of the rest possible.
    Repeated queries to known events cannot help in an at-most-budget game.
    """
    values = [b for _, b in worlds(word)]
    best = max(values) - min(values)  # stop now
    if not budget or not best:
        return best
    for i, event in enumerate(word):
        worst = 0
        for j, other in enumerate(word):
            if event == other:
                continue
            a, b = sorted((i, j))
            remaining = word[:a] + word[a + 1:b] + word[b + 1:]
            worst = max(worst, adaptive(remaining, budget - 1))
        best = min(best, worst)
    return best


def fixed_width(word, query):
    """Group full matchings by observations, including duplicate edge revelations."""
    if not query:
        vals = [b for _, b in worlds(word)]
        return max(vals) - min(vals)
    view = itemgetter(*query)
    groups = {}
    width = 0
    for mate, total in worlds(word):
        key = view(mate)
        if key not in groups:
            groups[key] = [total, total]
        else:
            bounds = groups[key]
            if total < bounds[0]:
                bounds[0] = total
            if total > bounds[1]:
                bounds[1] = total
            width = max(width, bounds[1] - bounds[0])
    return width


def audit_sets(word, d):
    """Use all choices of a maximum and a minimum, including wrapping arcs."""
    length = len(word)
    if not length:
        return {()}
    result = set()
    for start in range(length):
        if d[start] != max(d):
            continue
        for finish in range(length):
            if d[finish] != min(d):
                continue
            inside = {(start + k) % length for k in range((finish - start) % length)}
            slots = tuple(i for i, event in enumerate(word)
                          if (event == "P") == (i in inside))
            result.add(slots)
    return result


def separated(word, query):
    kept = [x for i, x in enumerate(word) if i not in query]
    changes = sum(a != b for a, b in zip(kept, kept[1:] + kept[:1]))
    return changes <= 2


def check(n):
    nwords = npairs = nstates = nfixed = npromised = 0
    for word in words(n):
        nwords += 1
        npairs += len(worlds(word))
        d = [0]
        for event in word:
            d.append(d[-1] + (1 if event == "P" else -1))
        lo, hi = max(d), n + min(d)
        width = hi - lo
        actual = {total for _, total in worlds(word)}
        assert actual == set(range(lo, hi + 1)), (word, actual, lo, hi)
        for q in range(n + 1):
            got = adaptive(word, q)
            nstates += 1
            assert got == max(0, width - q), (word, q, got, width)
        all_optimal = audit_sets(word, d)
        assert all_optimal and all(len(s) == width for s in all_optimal)
        promised = {query for s in all_optimal for q in range(width + 1)
                    for query in combinations(s, q)}
        npromised += len(promised)
        for q in range(len(word) + 1):
            for query in combinations(range(len(word)), q):
                nfixed += 1
                observed = fixed_width(word, query)
                assert (observed == 0) == separated(word, query), (word, query)
                assert observed >= max(0, width - q), (word, query, observed)
                if query in promised:
                    assert observed == width - q, (word, query, observed, width)
                if q == width:
                    assert (observed == 0) == (query in all_optimal), (word, query)
    return nwords, npairs, nstates, nfixed, npromised


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O, since this check uses assertions.")
    print("n words pairings adaptive_budgets fixed_sets predicted_subsets")
    counts = []
    for size in range(MAX_N + 1):
        counts.append(check(size))
        print(size, *counts[-1], flush=True)
    print("total", *(sum(col) for col in zip(*counts)))
    print("PASS")
