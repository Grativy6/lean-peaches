"""Small exhaustive check of the work audit. Run with Python 3.10+.

Each state lists all still possible task tables with the two error budgets
left in each. Both searches use only the observation rules. The claimed
formulas enter after each search has finished.
"""
from functools import cache
from itertools import product


def solve(n, a, b):
    """Return minimum worst-case lengths of fixed and adaptive panels."""
    if n < 1 or min(a, b) < 0:
        raise ValueError("Need at least one task and nonnegative budgets")
    all_pass = (1 << n) - 1
    initial = tuple((table, a, b) for table in range(1 << n))

    @cache
    def branches(state, task):
        """Keep only replies that still allow both answers to 'all pass?'."""
        pending = []
        for reply in (0, 1):
            survivors = []
            for table, fn, fp in state:
                truth = (table >> task) & 1
                fn -= truth > reply
                fp -= truth < reply
                if fn >= 0 and fp >= 0:
                    survivors.append((table, fn, fp))
            # Tables stay sorted. The sole capable table is the largest.
            if len(survivors) > 1 and survivors[-1][0] == all_pass:
                pending.append(tuple(survivors))
        return tuple(pending)

    @cache
    def adaptive(state):
        # If a reply leaves the entire state unchanged, choosing this task
        # cannot improve the worst case. Every other branch strictly loses
        # a table or spends at least one unit of a table's budget.
        choices = []
        for task in range(n):
            children = branches(state, task)
            if state not in children:
                choices.append(1 + max(map(adaptive, children), default=0))
        return min(choices)

    def fixed():
        # Breadth first over multisets of tasks. Reordering a fixed panel
        # only permutes the replies, since all error costs are additive.
        # A single next task must serve every surviving response history.
        layer = [(0, {initial})]
        depth = 0
        while layer:
            depth += 1
            following = []
            for first, states in layer:
                for task in range(first, n):
                    children = {c for s in states for c in branches(s, task)}
                    if not children:
                        return depth
                    following.append((task, children))
            layer = following
        raise AssertionError("No fixed strategy found")

    return fixed(), adaptive(initial)


def check():
    cases = list(product(range(1, 4), range(3), range(3))) + [(4, 1, 1)]
    for n, a, b in cases:
        actual = solve(n, a, b)
        expected = n * (a + b + 1), n * (b + 1) + a
        if actual != expected:
            raise AssertionError((n, a, b, actual, expected))
    print(f"Exhaustive search matched both minima in all {len(cases)} cases.")
    print(f"For 4 tasks and one error each way, fixed needs {actual[0]}, adaptive {actual[1]}.")


if __name__ == "__main__":
    check()
