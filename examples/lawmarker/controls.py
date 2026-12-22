"""Independent finite checks for Lawmarker. Run with python3 -B controls.py."""

from itertools import product


def check_flips(max_dates=10):
    """Index 0 is the baseline. Later entries record whether one fixed action passes."""
    paths = rescued = restorations = 0
    for dates in range(max_dates + 1):
        for path in product((False, True), repeat=dates + 1):
            paths += 1
            lasting = [i for i in range(1, len(path))
                       if not path[i - 1] and all(path[i:])]
            assert len(lasting) <= 1, path
            benefit = not path[0] and path[-1]
            assert benefit == (not path[0] and len(lasting) == 1), path
            if path == (True, False, True):
                assert lasting == [2] and not benefit
            rescued += benefit
            restorations += path[0] and bool(lasting)
    # A lasting flip can merely restore the original permission.
    assert restorations > 0  # The shortest example is (True, False, True).
    print(f"PASS {paths} Boolean paths with 0–{max_dates} updates, "
          f"{rescued} newly allowed, {restorations} restored")


def schedules(n, dates):
    probes = list(product(range(dates), range(1, n + 1)))
    for bits in product((False, True), repeat=len(probes)):
        yield {probe for probe, active in zip(probes, bits) if active}


def observations(schedule, caps):
    # Keep raw live-rule readings. Grouping below never assumes a particular decoder.
    probes = sorted(schedule)
    return [tuple(x <= path[t] for t, x in probes) for path in caps]


def decodable(readings, verdicts):
    """A decoder exists exactly when no reading requires two different answers."""
    table = {}
    for reading, verdict in zip(readings, verdicts):
        if reading in table and table[reading] != verdict:
            return False
        table[reading] = verdict
    return True


def check_widening(n=3, dates=3):
    caps = list(product(range(n + 1), repeat=dates))
    checks = good = universal = total = 0
    for schedule in schedules(n, dates):
        total += 1
        readings = observations(schedule, caps)
        works_for_all = True
        for b in range(n + 1):
            verdicts = [any(c > b for c in path) for path in caps]
            works = decodable(readings, verdicts)
            assert works == (b == n or all((t, b + 1) in schedule
                                            for t in range(dates))), (schedule, b)
            works_for_all &= works  # The decoder knows b.
            checks += 1
            good += works
        assert works_for_all == (len(schedule) == n * dates), schedule
        universal += works_for_all
    print(f"PASS widening N={n}, T={dates}, {len(caps)} cap histories, "
          f"{good}/{checks} schedule/baseline pairs decodable, "
          f"{universal}/{total} schedules work for every baseline")


def check_benefit(n=2, dates=2):
    caps = list(product(range(n + 1), repeat=dates))
    checks = good = 0
    for schedule in schedules(n, dates):
        readings = observations(schedule, caps)
        for b in range(n + 1):
            for actions in product(range(n + 1), repeat=dates):
                verdicts = [any(b < x <= c for x, c in zip(actions, path))
                            for path in caps]
                works = decodable(readings, verdicts)
                needed = {(t, x) for t, x in enumerate(actions) if x > b}
                assert works == (needed <= schedule), (schedule, b, actions)
                checks += 1
                good += works
    print(f"PASS benefit N={n}, T={dates}, {len(caps)} cap histories, "
          f"{good}/{checks} schedule/baseline/action combinations decodable")


def without_subject(path, own):
    """Replay absolute writes on one fixed case, omitting the subject's writes."""
    current = path[0]
    for is_subject, new_value in zip(own, path[1:]):
        if not is_subject:
            current = new_value
    return current


def check_attribution(max_edits=7):
    pairs = good = cases = gains = counterexamples = 0
    for n in range(max_edits + 1):
        assignments = list(product((False, True), repeat=n))
        # Every mask is a possible set of logged authorship labels.
        logs = {}
        for mask in assignments:
            selected = tuple(i for i in range(n) if mask[i])
            logs[selected] = [tuple(own[i] for i in selected) for own in assignments]
        for path in product((False, True), repeat=n + 1):
            changes = [i for i in range(n) if path[i] != path[i + 1]]
            first = changes[0] if changes else n
            needed = {i for i in range(n) if path[-1] and
                      any(path[j] != path[i + 1] for j in range(i + 1))}
            assert needed == (set(range(first, n)) if path[-1] else set())
            outcomes = []
            for own in assignments:
                replay = without_subject(path, own)
                gain = path[-1] and not replay
                owns_last = bool(path[-1] and changes and own[changes[-1]])
                assert not gain or owns_last, (path, own)
                # The outsider repeats the subject's pass, so removal still passes.
                if path == (False, True, True) and own == (True, False):
                    assert owns_last and not gain
                outcomes.append(gain)
                cases += 1
                gains += gain
                counterexamples += owns_last and not gain
            for selected, readings in logs.items():
                works = decodable(readings, outcomes)
                assert works == needed.issubset(selected), (path, selected)
                pairs += 1
                good += works
    print(f"PASS attribution 0–{max_edits} edits, {good}/{pairs} history/mask pairs decodable")
    print(f"{cases} ownership replays, {gains} gains, "
          f"{counterexamples} cases with the last enabling switch but no gain")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    check_flips()
    check_widening()
    check_benefit()
    check_attribution()
