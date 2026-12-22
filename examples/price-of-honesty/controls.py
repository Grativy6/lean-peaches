"""The Price of Honesty — finite controls. Run with python3 controls.py.

Each row lists (destination, cost) choices from one state. The disclosure
stays fixed and there is no new evidence. Walks can stop at any time.
These checks cover small instances. The general argument is in Lean.
"""

from itertools import product


def graphs(n):
    """Each ordered pair admits neither edge, a free edge, a +1 edge, or both."""
    choices = [(), (0,), (1,), (0, 1)]
    rows = [
        tuple((v, cost) for v, costs in enumerate(row) for cost in costs)
        for row in product(choices, repeat=n)
    ]
    return product(rows, repeat=n)


def cycle_test(graph):
    """Compute reflexive transitive closure, then locate +1 edges with a return."""
    reach = [{u} | {v for v, _ in row} for u, row in enumerate(graph)]
    for k in range(len(graph)):
        for destinations in reach:
            if k in destinations:
                destinations.update(reach[k])
    sources = {
        u for u, row in enumerate(graph)
        if any(cost == 1 and u in reach[v] for v, cost in row)
    }
    return reach, sources


def walk_test(graph, start):
    """Search (state, charges) until n charges occur or all pairs are exhausted.

    Repeated pairs have identical continuations. Free cycles therefore need
    no step limit. Since costs are 0 or 1, no walk can skip the count n.
    """
    n = len(graph)
    pending = [(start, 0)]
    seen = set(pending)
    best = 0
    while pending:
        u, count = pending.pop()
        for v, cost in graph[u]:
            total = count + cost
            if total == n:
                return n
            pair = (v, total)
            if pair not in seen:
                seen.add(pair)
                pending.append(pair)
                best = max(best, total)
    return best


def least_budget(graph, start, reachable):
    """Find the least starting credit below n by trying integer assignments.

    Credit cannot increase along any edge. Thus a candidate with initial
    credit b only needs values 0 through b on the reachable states.
    """
    others = sorted(reachable - {start})
    edges = [(u, v, c) for u in reachable for v, c in graph[u]]
    for b in range(len(graph)):
        for values in product(range(b + 1), repeat=len(others)):
            credit = dict(zip(others, values))
            credit[start] = b
            if all(credit[u] >= c + credit[v] for u, v, c in edges):
                return b
    return None


def check(graph):
    reach, sources = cycle_test(graph)
    for start, reachable in enumerate(reach):
        cycle = bool(reachable & sources)
        count = walk_test(graph, start)
        if cycle != (count == len(graph)):
            raise AssertionError((graph, start, "cycle", cycle, "count", count))
        if not cycle:
            budget = least_budget(graph, start, reachable)
            if budget != count:
                raise AssertionError((graph, start, "budget", budget, "count", count))
        yield count


def regressions():
    # Expected counts are for start 0. None means n charges are attainable.
    cases = [
        ("no edges", ((),), 0),
        ("unreachable charged loop", ((), ((1, 1),)), 0),
        ("silent cycle", (((1, 0),), ((0, 0),)), 0),
        ("silent cycle with charged exit", (((1, 0),), ((0, 0), (2, 1)), ()), 1),
        ("n-1 charged chain", (((1, 1),), ((2, 1),), ()), 2),
        ("charged self-loop", (((0, 1),),), None),
        ("free prefix and return", (((1, 0),), ((2, 1),), ((1, 0),)), None),
        ("both costs on one pair", (((0, 0), (0, 1)),), None),
    ]
    for name, graph, expected in cases:
        actual = next(check(graph))
        if actual != (len(graph) if expected is None else expected):
            raise AssertionError((name, actual, expected))
    print(f"Named regressions passed: {len(cases)}")


def main():
    regressions()
    total = bounded = 0
    for n in (1, 2, 3):
        counts = [0] * (n + 1)
        systems = 0
        for graph in graphs(n):
            systems += 1
            for count in check(graph):
                counts[count] += 1
        if systems != 4 ** (n * n) or sum(counts) != n * systems:
            raise AssertionError(("incomplete enumeration", n, systems, counts))
        total += sum(counts)
        bounded += sum(counts[:-1])
        print(f"n={n}  graphs={systems}  graph/start pairs={sum(counts)}  "
              f"attain n={counts[n]}  finite maxima={dict(enumerate(counts[:-1]))}")
    print(f"Passed: {total} cycle/walk comparisons, "
          f"{bounded} exact maximum/least budget comparisons.")


if __name__ == "__main__":
    main()
