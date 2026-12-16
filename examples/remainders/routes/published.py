"""Read-only check of the published one-supplier reader, using a local Git checkout."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json, subprocess, sys
import check

PIN = "851f4931d3229e5c4f16f80787ef73a7bab9643e"


def partitions(n, old=()):
    """Restricted growth strings. One representative per equivalence relation."""
    if len(old) == n:
        yield old
        return
    for j in range(2 + max(old, default=-1)):
        yield from partitions(n, old + (j,))


def test(api):
    values = [0] + [1]*6
    runs, lengths = 0, {}
    for labels in partitions(6):
        ids = [0] + [i+1 for i in labels]
        rows = [check.packet(x, [i]) for x, i in zip(values, ids)]
        fits = check.acceptable(rows, set(ids), 1)
        result = api.solve(values, 1, sources=ids, moduli=(2,))
        assert result["status"] == "minimum" and result["source_verified"] is False
        picked = frozenset(i-1 for i in result["rows"])
        assert picked in fits and len(picked) == len(fits[0])
        lengths[len(picked)] = lengths.get(len(picked), 0) + 1
        for s in check.subsets(range(7)):
            probe = api.solve(values, 1, check=[i+1 for i in s], sources=ids)
            assert (probe["status"] == "sufficient") == (s in fits)
            runs += 1
    assert lengths == {2:1, 3:202}
    try:
        api.solve(values, 1, sources=[0, [3,4,5,6], 2,3,4,5,6])
    except ValueError as err:
        reason = str(err)
        assert "one nonnegative source label" in reason
    else:
        raise AssertionError("Reader scope changed")
    flat = api.solve(values, 1, sources=list(range(7)), moduli=(2,))
    selected = set(i-1 for i in flat["rows"])
    assert selected == {0,1,2}
    failures = []
    for shape in (check.RING, check.TWIN):
        rows = check.pairs(shape)
        live = check.live(rows, {"D"})
        assert selected & live == {0}
        for take in check.subsets(range(1,7),2):
            assert any(check.live(rows,{a}).isdisjoint(take) for a in check.NAMES)
        short = api.summarize(values[i] for i in live & selected)
        full = api.summarize(values[i] for i in live)
        assert short == (0,0) and full == (0,1)
        failures.append(dict(tags=shape, after_D=sorted(live), short=short, full=full))
    return dict(pin=PIN, minima=lengths, fixed_checks=runs, overlap_input=reason,
                partition_row_numbers=flat["rows"], actual_cards=sorted(selected), cases=failures)


def run(repo):
    with TemporaryDirectory(prefix="six-suppliers-") as temp:
        for mod in ("witnesses", "carry", "changes", "reveal", "gaps", "math_shelf", "residues"):
            path = mod+".py"
            blob = subprocess.check_output(["git", "--no-optional-locks", "-C", repo,
                                            "show", PIN+":"+path], timeout=15)
            (Path(temp)/path).write_bytes(blob)
        sys.path.insert(0,temp)
        import witnesses
        assert Path(witnesses.__file__).parent == Path(temp)
        return test(witnesses)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(run(Path(sys.argv[1]).resolve()), indent=2))
