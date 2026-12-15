"""Two readings, how many sources? Offline finite experiment. Python 3.10+."""
import argparse
from itertools import product
import json
from pathlib import Path

# Binary input order is hint, left note, right note. Index 7 means 111.
ROWS = tuple(product((0, 1), repeat=3))
OWN = tuple((a, b) for h, a, b in ROWS)
ECHO = tuple((h, h) for h, a, b in ROWS)
VOTE = tuple((int(h+a+b >= 2),) * 2 for h, a, b in ROWS)
SPLIT = (1, 2, 5, 6)
AGREE = (0, 3, 4, 7)
BOUNDARY = (3, 4)
BITS = tuple(product((0, 1), repeat=8))
MONO = tuple(f for f in BITS if f[7] and all(
    f[i] <= f[i | bit] for i in range(8) for bit in (1, 2, 4)))
PAIRS = tuple(tuple(zip(a, b, strict=True)) for a, b in product(MONO, repeat=2))


def label(rule):
    return {OWN: "own", ECHO: "echo", VOTE: "majority"}.get(rule, "other")


def trials(indices):
    return [f"r{i:03b}" for i in indices]


def agrees(left, right, indices):
    return all(left[i] == right[i] for i in indices)


def certificates(target):
    """Find all inclusion-minimal sufficient sets of additional trials."""
    out = []
    for mask in range(128):
        indices = {i for i in range(7) if mask & (1 << i)}
        if any(known <= indices for known in out):
            continue
        if sum(agrees(f, target, indices) for f in PAIRS) == 1:
            out.append(indices)
    return out


def follow(start, parent, terminals):
    """A finite single-parent copy trail. A missing parent never creates a root."""
    path = []
    while start not in path:
        path.append(start)
        if start in terminals:
            return path, "terminal"
        if start not in parent:
            return path, "missing"
        start = parent[start]
    return path, "cycle"


def relation(parent):
    # An observed shared copy settles overlap even if its own source is unknown.
    x, a = follow("left", parent, {"X", "Y"})
    y, b = follow("right", parent, {"X", "Y"})
    if set(x) & set(y):
        return "shared"
    if a == b == "terminal":
        return "distinct"
    return "open"


def paths(x, y):
    return {"left": "copy1", "right": "copy2", "copy1": x, "copy2": y}


def board():
    """Only retained fields count as observations. State IDs locate examples."""
    states = []
    for n, rule in enumerate(PAIRS):
        tag = label(rule)
        key = tag if tag != "other" else f"other{n}"
        replies = {q: f"{a}{b}" for q, (a, b) in zip(trials(range(8)), rule, strict=True)}
        for x, y in product("XY", repeat=2):
            answers = dict(replies, rule=tag, left=x, right=y, overlap=relation(paths(x, y)))
            states.append(dict(id=f"{key}-{x}{y}", reading="both said yes at 111", answers=answers))
    return dict(questions=list(states[0]["answers"]), states=states)


def check():
    assert len(MONO) == 19 and len(PAIRS) == 361
    assert agrees(VOTE, OWN, AGREE) and agrees(VOTE, ECHO, SPLIT)
    menu = [OWN, ECHO, VOTE]
    assert all(len({t[i] for t in menu}) < 3 for i in range(8))
    assert len({(t[3], t[2]) for t in menu}) == 3
    assert certificates(OWN) == [set(SPLIT)]
    assert certificates(ECHO) == [set(BOUNDARY)]
    assert certificates(VOTE) == [set(range(1, 7))]
    assert sum(agrees(f, OWN, AGREE) for f in PAIRS) == 81
    # In the isolated comparison each desk may see the hint and just its own note.
    isolated = [f for f in PAIRS if all(f[i][0] == f[i^1][0] and f[i][1] == f[i^2][1]
                                        for i in range(8))]
    assert len(isolated) == 25
    assert [f for f in isolated if agrees(f, OWN, BOUNDARY)] == [OWN]
    assert all(sum(f[i] == OWN[i] for f in isolated) > 1 for i in range(7))
    # Without monotonicity a single untried pattern can always hide a change.
    assert sum(f[7] for f in BITS)**2 == 16384
    for target in (OWN, ECHO, VOTE):
        for i in range(7):
            other = list(target)
            a, b = other[i]
            other[i] = (1-a, b)
            assert other != list(target) and agrees(other, target, set(range(8)) - {i})
    assert relation({"left": "L", "right": "R"}) == "open"
    assert relation(paths("X", "Y")) == "distinct"
    assert relation(paths("X", "X")) == "shared"
    assert relation(paths("draft", "draft")) == "shared"
    assert relation(paths("left", "Y")) == "open"
    assert follow("left", paths("left", "Y"), set())[1] == "cycle"
    states = board()["states"]
    assert len(states) == 1444
    possible = {}
    for state in states:
        a = state["answers"]
        observation = tuple(a[q] for q in trials(range(8)))
        possible.setdefault(observation, []).append(a["overlap"])
    assert len(possible) == 361
    assert all(sorted(v) == ["distinct", "distinct", "shared", "shared"]
               for v in possible.values())
    return {"rule_pairs": len(PAIRS), "matching_own_on_equal_notes": 81,
            "minimum_extra_trials": {label(t): trials(sorted(certificates(t)[0]))
                                     for t in (OWN, ECHO, VOTE)},
            "source_completions_per_rule": 4}


def with_clean():
    """Use the published CLEAN readers on PYTHONPATH. No agent calls."""
    import changes
    import reveal

    data = board()
    def candidates(target, indices, case="own-XY", extra=()):
        result = changes.analyze(data, target, by=trials(indices) + list(extra),
                                 case=case, show=True)
        assert not result["link_verified"] and not result["proof_replayed"]
        return result["case"]["answers"]

    assert candidates("rule", ()) == ["echo", "majority", "other", "own"]
    assert candidates("rule", AGREE) == ["majority", "other", "own"]
    assert candidates("rule", SPLIT) == ["own"]
    assert candidates("rule", BOUNDARY, "echo-XX") == ["echo"]
    assert candidates("rule", range(1, 7), "majority-YX") == ["majority"]
    assert candidates("overlap", range(8)) == ["distinct", "shared"]
    assert candidates("overlap", range(8), extra=["left"]) == ["distinct", "shared"]
    assert candidates("overlap", range(8), extra=["left", "right"]) == ["distinct"]
    assert candidates("overlap", range(8), "own-XX", ["left", "right"]) == ["shared"]
    r = reveal.analyze(data, "right", "overlap", [*trials(range(8)), "left"], "own-XY")
    c = r["case"]
    assert [c[k] for k in ("before", "answer_alone", "together", "separate_sources")] == [2,2,1,2]
    assert not r["link_comparison"]["link_verified"]
    # Sharing the relation can leave both individual labels unresolved.
    for side in ["left", "right"]:
        q = reveal.analyze(data, "overlap", side, trials(range(8)), "own-XY")
        assert q["case"]["together"] == 2
    return c


def compare_ledger():
    """Rebuild the four-state example from CLEAN's dependency graphs."""
    import corroboration
    import changes

    here = Path(__file__).resolve().parent
    cases = Path(corroboration.__file__).resolve().parent / "pilots/disclosure/reports.json"
    full = corroboration.board(json.loads(cases.read_bytes()))
    assert full == json.loads((here / "board.json").read_bytes())
    baseline = dict(full, states=full["states"][:2])
    c = changes.analyze(full, "second", by=["match"], case="copy", against=baseline, show=True)
    assert c["case"]["baseline_answers"] == ["yes"]
    assert c["case"]["answers"] == ["no", "open", "yes"]
    for s in full["states"]:
        answer = changes.analyze(full, "second", by=["route"], case=s["id"], show=True)
        assert answer["case"]["answers"] == [s["answers"]["second"]]
    return c["case"]["answers"]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group()
    for flag in ("board", "clean"):
        flags.add_argument("--" + flag, action="store_true")
    args = parser.parse_args()
    report = check()
    if args.clean:
        report["source_comparison"] = with_clean()
        report["ledger_agreement"] = compare_ledger()
    print(json.dumps(board() if args.board else report,
                     ensure_ascii=False, indent=None if args.board else 2))
