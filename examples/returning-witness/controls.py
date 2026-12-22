"""Exhaustive checks for one witness key on all directed graphs of 1–3 desks."""

from itertools import combinations, product


def subsets(items):
    for size in range(len(items) + 1):
        for group in combinations(items, size):
            yield set(group)


def reachable(edges, starts):
    """Search from the given desks, including the starts themselves."""
    seen = set(starts)
    pending = list(starts)
    while pending:
        desk = pending.pop()
        for sender, receiver in edges:
            if sender == desk and receiver not in seen:
                seen.add(receiver)
                pending.append(receiver)
    return seen


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions.")
    graphs = cases = unique = additions = desk_checks = ambiguous_desks = 0
    for n in range(1, 4):
        desks = range(n)
        pairs = list(product(desks, repeat=2))  # Includes self-loops.
        choices = list(subsets(desks))
        for edges in subsets(pairs):
            graphs += 1
            downstream = {v: reachable(edges, {v}) for v in desks}
            # Take an actual first edge, then any path back to its sender.
            cyclic = {u for u, v in edges if u in downstream[v]}
            after_cycle = reachable(edges, cyclic)
            for seeds in choices:
                cases += 1
                reached = reachable(edges, seeds)
                solutions = [
                    q for q in choices
                    if q == seeds | {v for u, v in edges if u in q}
                ]
                assert reached in solutions, (edges, seeds)
                assert all(reached <= q for q in solutions), (edges, seeds)
                assert (len(solutions) == 1) == (cyclic <= reached), (edges, seeds)
                unique += len(solutions) == 1
                # Compare each desk's answers over every locally consistent ledger.
                for desk in desks:
                    votes = {desk in q for q in solutions}
                    assert (votes == {True}) == (desk in reached), (edges, seeds, desk)
                    assert (len(votes) == 2) == (desk in after_cycle - reached), (edges, seeds, desk)
                    desk_checks += 1
                    ambiguous_desks += len(votes) == 2
                for u, v in pairs:
                    expected = reached | downstream[v] if u in reached else reached
                    actual = reachable(edges | {(u, v)}, seeds)
                    assert actual == expected, (edges, seeds, u, v)
                    additions += 1
    print(f"PASS for 1–3 desks, {graphs} graphs and {cases} graph/source pairs")
    print(f"{unique} unique solutions, {cases - unique} ambiguous cases")
    print(f"{desk_checks} desk checks, {ambiguous_desks} allow both answers")
    print(f"{additions} edge insertions checked, including existing edges")


if __name__ == "__main__":
    main()
