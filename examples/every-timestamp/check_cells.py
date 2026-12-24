"""Exact decision trees for the yes/no model in CELL.md. Python 3.9+."""

from functools import lru_cache
from itertools import combinations, permutations


def ranks(n):
    """Choose locations of the penalties. Each earlier non-penalty is an E."""
    for ps in combinations(range(2 * n), n):
        yield tuple(p - i for i, p in enumerate(ps))


def cell_masks(n, matchings):
    """One bit per possible bijection. One mask per yes/no question."""
    return {
        (i, j): sum(1 << k for k, f in enumerate(matchings) if f[i] == j)
        for i in range(n)
        for j in range(n)
    }


def optimal(groups, masks, full):
    """Minimize over the next cell and maximize over its two possible answers."""
    @lru_cache(None)
    def search(state, budget):
        if any(state & g == state for g in groups):
            return True
        if not budget:
            return False
        for mask in masks:
            yes = state & mask
            if 0 < yes < state:
                if search(state ^ yes, budget - 1) and search(yes, budget - 1):
                    return True
        return False

    for budget in range(len(masks) + 1):
        if search(full, budget):
            return budget
    raise AssertionError("All cells determine the matching")


def fixed_list(rs, c):
    """Use the smaller side of each row after cutting after c explanations."""
    n = len(rs)
    for i, r in enumerate(rs):
        # In rotated order, E_j precedes P_i exactly on this circular segment.
        before = {(c + t) % n for t in range((r - c) % n)}
        # r=n, c=0 is a special case. All entries lie on the same side.
        if r == n and c == 0:
            before = set(range(n))
        smaller = before if 2 * len(before) <= n else set(range(n)) - before
        for j in smaller:
            yield i, j


def check_word(rs, matchings, cells):
    n = len(rs)
    groups = {}
    for k, f in enumerate(matchings):
        score = sum(j >= r for j, r in zip(f, rs))
        groups[score] = groups.get(score, 0) | (1 << k)
    full = (1 << len(matchings)) - 1
    costs = [
        sum(min(abs(r - c), n - abs(r - c)) for r in rs)
        for c in range(max(1, n))
    ]
    answer = min(costs)
    if n <= 5:
        observed = optimal(tuple(groups.values()), tuple(cells.values()), full)
        assert answer == observed, (rs, answer, observed)
        odd = sum(g for score, g in groups.items() if score % 2)
        parity = optimal((odd, full ^ odd), tuple(cells.values()), full)
        assert parity == answer, (rs, parity, answer)
    for c, cost in enumerate(costs):
        if cost != answer:
            continue
        queries = set(fixed_list(rs, c))
        assert len(queries) == answer
        # A transcript records the positions of the yes answers.
        seen = {}
        for f in matchings:
            transcript = tuple((i, j) for i, j in enumerate(f) if (i, j) in queries)
            score = sum(j >= r for j, r in zip(f, rs))
            assert seen.setdefault(transcript, score) == score, (rs, c, f)
    # Independently enumerate the column strings in the last proof step.
    for v in range(1 << n):
        best = 0
        for r in rs:
            disagreements = bin(v ^ ((1 << n) - (1 << r))).count('1')
            best += min(disagreements, n - disagreements)
        assert best >= answer, (rs, v)
    return answer


def main():
    small = large = worlds = 0
    for n in range(7):
        matchings = list(permutations(range(n)))
        cells = cell_masks(n, matchings)
        for rs in ranks(n):
            value = check_word(rs, matchings, cells)
            if rs == tuple(range(1, n + 1)):
                assert value == n * n // 4
            small += n <= 5
            large += 1
            worlds += len(matchings)
    print('Exact adaptive optima for count and parity for every word through five pairs:', small)
    print('All minimizing cuts and column strings through six pairs:', large)
    print('Word and matching combinations:', worlds)


if __name__ == '__main__':
    main()
