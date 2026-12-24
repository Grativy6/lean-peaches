"""Finite cross-checks for Swap and Crowd. Run with python3 exhaustive.py."""

from itertools import combinations, product


def scores(replies):
    """Stopping at 0 is free. Each reply read costs 2."""
    return [sum(replies[:t]) - 2 * t for t in range(len(replies) + 1)]


def unique_best(points, exclude=None):
    allowed = [t for t in range(len(points)) if t != exclude]
    high = max(points[t] for t in allowed)
    winners = [t for t in allowed if points[t] == high]
    return winners[0] if len(winners) == 1 else None


def check_swaps():
    arrays = swaps = losses = improvements = candidates = 0
    for n in range(2, 7):
        for replies in product(range(5), repeat=n):
            arrays += 1
            old = scores(replies)
            a = unique_best(old)
            for k in range(1, n):
                swaps += 1
                # The boundary k falls between reply indices k-1 and k.
                swapped = list(replies)
                swapped[k - 1], swapped[k] = swapped[k], swapped[k - 1]
                new = scores(swapped)
                b = unique_best(new)
                if a is not None and b is not None and a != b:
                    change = new[b] - old[a]
                    if (change == 0 or (change < 0) != (k == a)
                            or (change > 0) != (k == b)):
                        raise AssertionError(("direction", replies, k, a, b, old, new))
                    losses += change < 0
                    improvements += change > 0

                # Test every possible destination, even with ties or no switch.
                runner = unique_best(old, exclude=k)
                drop = replies[k - 1] - replies[k]
                for t in range(n + 1):
                    candidates += 1
                    actual = t != k and b == t
                    predicted = runner == t and old[k] - old[t] < drop
                    if actual != predicted:
                        raise AssertionError(("runner-up", replies, k, t, old, new))
    print(f"{arrays:,} arrays, {swaps:,} swaps, {losses:,} strict switches with loss, "
          f"{improvements:,} with gain, {candidates:,} runner-up checks")


def crowd_totals(values, delay):
    # Each person can leave at once and pays 1 per turn if they enter.
    turns = sum(delay for value in values if value > delay)
    net = sum(max(0, value - delay) for value in values)
    return turns, net


def check_crowds():
    cases = 0
    for size in range(5):
        for values in product(range(7), repeat=size):
            for d, e in combinations(range(1, 7), 2):
                cases += 1
                before, old = crowd_totals(values, d)
                after, new = crowd_totals(values, e)
                lost = sum(value for value in values if d < value <= e)
                if old - new != after - before + lost:
                    raise AssertionError(("crowd balance", values, d, e))
    print(f"{cases:,} crowd balance checks")


def check():
    check_swaps()
    check_crowds()


if __name__ == "__main__":
    check()
