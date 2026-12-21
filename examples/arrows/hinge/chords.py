"""Small finite facts used when there are eight distinct shifts or only two."""

import sys
from pathlib import Path
sys.path.append(str(Path(__file__).resolve().parent.parent / "turn"))
from frames import (
    H,
    I,
    D,
    sq,
    dot,
    sc,
    neg,
    cross,
    sub,
    gaps,
    groups,
    poses,
    turn,
    labelling,
)
from itertools import combinations
from collections import Counter

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    for size, idx in [((8, -4), 0), ((4, 0), 1)]:
        # The first two oriented lines are (0,1,-p),(0,1,p).
        s = [sub(g[1], g[0] if idx == 0 else neg(g[0])) for g in groups()]
        assert (
            set(s)
            == {v for v in gaps(H) if sq(v) == size}
            == {v for v in gaps(I) if sq(v) == size}
        )
        assert len(set(s)) == 30
    q = {
        sum(not any(cross(a, sub(b, c))) for b, c in combinations(I, 2))
        for a in gaps(I)
    }
    assert q == {1, 4}
    print("Each short or medium chord orbit has 30 directed differences.")
    for n, c, s in poses:
        Z, labels, k = labelling(turn(c, s))
        if n == 1:
            six = {x for x, m in Z.items() if m.bit_count() == 6}
            assert six == {sc(D, h) for h in H}
            assert max(m.bit_count() for m in labels) == 6
            covers = [(x, y) for x, y in combinations(six, 2) if Z[x] | Z[y] == 4095]
            assert len(covers) == 32 and all(x == neg(y) for x, y in covers)
        else:
            assert k > 2
    print("Exactly 32 pairs of free shifts covering I. Every pair is h and -h.")
