"""Independent finite checks. Run from any folder, with Python 3.11+."""
from collections import Counter, defaultdict
from itertools import combinations, chain
from pathlib import Path
from functools import reduce
from operator import or_
import json
import re

import twelve as ref


ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Keep assertion checks on")


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def constant(name):
    return json.loads(re.search(r"^const " + name + r" = (.+);$", read("app.js"), re.M)[1])


def sources():
    # Replay the exact Gen 1 face check and recover the masks from its output.
    data = ref.check()
    assert (json.dumps(data, separators=(",", ":")) + "\n").encode() == (ROOT / "witness.json").read_bytes()
    solids = {s: [t[0] for t in rec["groups"]] for s, rec in data["solids"].items()}
    assert list(solids.items()) == list(constant("groups").items())
    for key, ids in zip(["tet", "oct", "cube", "ico", "dod"], solids.values(), strict=True):
        for path in ["lean/pinned/Twelve.lean", "rocq/pinned/ArrowCode.v"]:
            row = re.search(r"\b" + key + r" := \[([^]]+)\]", read(path))[1]
            assert list(map(int, re.findall(r"\d+", row))) == ids
    return data, list(chain.from_iterable(solids.values()))


def positions(data):
    def encode(x, i=0, j=0):
        assert x[0][2] == x[1][2] == x[2][2] and all(a[3] == 0 for a in x)
        return tuple(chain.from_iterable(a[:2] for a in x)) + (x[0][2], i, j)

    arrows = [encode(t) for t in ref.F]
    for a, (i, j) in zip(ref.axes, [(1, 0), (0, 1), (-1, -1)], strict=True):
        arrows.extend([encode((a,)*3, i, j), encode((ref.inv(a),)*3, i, j)])
    rocq = re.findall(r"^  mark ([0-9 ()-]+)(?:;|\])", read("rocq/pinned/ArrowCode.v"), re.M)
    assert [tuple(map(int, re.findall(r"-?\d+", row))) for row in rocq] == arrows
    c = encode(ref.center)
    rooms = defaultdict(list)
    for m in range(4096):
        selected = [x for i, x in enumerate(arrows) if m >> i & 1]
        key = tuple(sum(x[j] for x in selected)-t for j, t in enumerate(c))
        rooms[key].append(m)
    sizes = Counter(map(len, rooms.values()))
    assert sizes == {1:3966, 2:65}
    pairs = sorted(tuple(p) for p in rooms.values() if len(p) == 2)
    assert pairs == [(i, i+4032) for i in range(64)] + [(1349, 2746)]
    assert rooms[(0,)*9] == [1349, 2746]
    for rec in data["solids"].values():
        for x, g in zip(rec["points"], rec["groups"], strict=True):
            assert rooms[encode(x)] == g
            assert all(g[0] & m == g[0] for m in g)
            for d in range(4096):
                assert any((m & d) == 0 for m in g) == (g[0] & d == 0)
    print("4096 labels incl. empty -> 4031 sites. 64 loop pairs + center. 204800 target survival checks.")


def ask(qs, d):
    return sum(bool(q & d) << i for i, q in enumerate(qs))


def digits(d):
    return tuple(i+1 for i in range(12) if d >> i & 1)


def tests(masks):
    # An independent four-probe obstruction using all 66 failure pairs.
    # A bit set in the integer below means that those two causes still agree.
    singles = [1 << i for i in range(12)]
    pairs = list(combinations(singles, 2))
    ties = [sum((bool(a&q) == bool(b&q)) << k for k, (a, b) in enumerate(pairs)) for q in masks]
    spectrum = Counter((w & x & y & z).bit_count() for w,x,y,z in combinations(ties, 4))
    assert sum(spectrum.values()) == 230300 and min(spectrum) == 1
    print("230300 quartets even with a failure promised. Fewest unresolved pairs:", min(spectrum))
    assert [q for q in masks if bool(64 & q) != bool(1024 & q)] == masks[:4]

    fixed, guide = constant("fixed"), constant("guide")
    terms = read("common/MissingArrow.terms")
    row = terms.split("@@ five\n")[1].split("@@ guide\n")[0]
    assert fixed == list(map(int, re.findall(r"\d+", row)))
    def describe(t):
        return "stopQ" if t is None else f"(askQ {t[0]} {describe(t[1])} {describe(t[2])})"
    assert describe(guide)[1:-1] == " ".join(terms.split("@@ guide\n")[1].split("@@ ")[0].split())
    cases = singles+[0]
    assert len(fixed) == 5 and set(fixed) <= set(masks)
    assert len({ask(fixed, d) for d in cases}) == 13
    def go(t, ds, prefix=()):
        if t is None:
            assert len(ds) == 1
            yield len(prefix)
            return
        q, yes, no = t
        assert q in fixed and q not in prefix
        yield from go(yes, [d for d in ds if q&d], prefix+(q,))
        yield from go(no, [d for d in ds if not q&d], prefix+(q,))
    depths = list(go(guide, cases))
    assert Counter(depths) == {3:3, 4:10} and sum(depths) == 49
    print("13 states, five fixed corner IDs:", fixed)
    print("Adaptive depths 3 x 3 and 4 x 10. Total 49 versus 65.")


def unrestricted(masks):
    groups = defaultdict(list)
    for d in range(4096):
        groups[ask(masks, d)].append(d)
    small = [[digits(d) for d in ds if d.bit_count() <= 2] for ds in groups.values()]
    ties = [tuple(t) for t in small if len(t) > 1]
    assert sum(map(len, small)) == 79 and sum(map(bool, small)) == 75
    assert set(ties) == {((7,8), (9,10), (11,12)), ((7,9), (9,11)), ((8,9), (9,12))}
    assert len(groups) == 377
    print("At most two losses: 79 states, 75 answer patterns. Ties in one-based arrow numbers:", ties)
    # When every failure pattern is allowed, a fixed reading list preserves
    # the entire display iff it includes each union-irreducible target.
    need = []
    for m in masks:
        smaller = [q for q in masks if q != m and q&m == q]
        u = reduce(or_, smaller, 0)
        if u != m:
            need.append(m)
            # Keep exactly m or exactly u. Their patterns differ only here.
            assert ask(masks, 4095^m) ^ ask(masks, 4095^u) == 1 << masks.index(m)
    assert len(need) == 25
    for m in masks:
        assert reduce(or_, (q for q in need if q&m == q), 0) == m
    assert len({ask(need, d) for d in range(4096)}) == len(groups)
    print("All losses: 4096 states, 377 answer patterns. Exact 25 mandatory fixed tests to restore all 50:", need)


if __name__ == "__main__":
    data, masks = sources()
    positions(data)
    tests(masks)
    unrestricted(masks)
    print("PASS #037. Angle independence uses the geometric proof. No lower bound for a redesigned frame.")
