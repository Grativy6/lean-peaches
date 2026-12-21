"""A count of the orientations independent of the pair-frame search.
Reuse only the coordinate arithmetic, six-arrow data and candidate rotations.
"""

from collections import Counter
from itertools import permutations
from frames import D, F, H, I, cross, dot, gaps, groups, poses, sc, sq, turn


def types(directions):
    return Counter(
        (sq(a), sq(b), dot(a, b))
        for a, b in permutations(directions, 2)
        if any(cross(a, b))
    )


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    chords = gaps(I)
    source = types(chords)
    lengths = {sq(x) for x in chords}
    target_set = {x for x in gaps(H) if sq(x) in lengths}
    target = types(target_set)
    expected = 2 * sum(n * target[k] for k, n in source.items())
    print("Source / target pairs", source.total(), target.total())
    print("Maps with a marked ordered pair, counted by Gram matrices", expected)

    # Composing on the right gives 120 maps to each placement.
    # Composing on the left gives the orbit of each placement.
    signed = list(groups())
    assert len(set(signed)) == 120
    total, all_sets = 0, set()
    A = {sc(D, h) for h in target_set}
    for n, c, s in poses:
        S = turn(c, s)
        assert all(
            dot(x, y) == Dscale(dot(u, v)) for x, u in zip(S, I) for y, v in zip(S, I)
        )
        images = orbits_for_tally(S, signed)
        assert len(images) == n and not all_sets.intersection(images)
        all_sets.update(images)
        meetings = [types(gaps(X) & A).total() for X in images]
        assert min(meetings) > 0 and min(meetings) == max(meetings)
        total += sum(meetings) * len(signed)
        print(n, "placements with", meetings[0], "marked pairs each")
    print("Maps with a marked ordered pair, counted by placements", total)
    assert total == expected == 1108800 and len(all_sets) == 52
    print("All matching ordered pairs accounted for.")


def orbits_for_tally(S, signed):
    # The six outer products in physical space sum to 2L times the identity.
    # Thus each signed permutation acts on x by sum (x.F_i) G_i / (2L).
    from frames import L, times, mul, divide, add

    den = sc(2, L)
    conjugate = (den[0] + den[1], -den[1])
    q = mul(den, conjugate)[0]

    def image(x, G):
        v = (0,) * 6
        for f, g in zip(F, G):
            v = add(v, times(dot(x, f), g))
        return divide(times(conjugate, v), q)

    answer = set()
    for G in signed:
        assert tuple(image(x, G) for x in F) == G
        answer.add(tuple(sorted(image(x, G) for x in S)))
    return answer


def Dscale(q):
    return sc(D * D, q)


if __name__ == "__main__":
    main()
