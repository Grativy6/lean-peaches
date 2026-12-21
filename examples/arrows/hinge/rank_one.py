"""Recover the rank-one coefficient rows over Q(phi,sqrt(2))."""

from frames import *


def decode(path):
    return [tuple(map(int, l.split())) for l in open(path)]


def exact():
    cases = decode("missing")
    seen = set(r[1] for r in cases)
    Y = {
        i: tuple(map(int, l.split()))
        for i, l in enumerate(open("fullaxes"))
        if i in seen
    }
    pats = decode("two4")
    zero = (0,) * 6

    def skew(x, y, j, k):
        u, w = x
        v, r = y

        def test(a, b):
            return sub(
                mul((a[j], a[j + 3]), (b[k], b[k + 3])),
                mul((a[k], a[k + 3]), (b[j], b[j + 3])),
            )

        return (
            add(test(u, v), sc(2, test(w, r))) == O and add(test(u, r), test(w, v)) == O
        )

    for ix, j, m, n, bad in cases:
        assert n == 1 and bad
        h = Y[j][:6]
        s = Y[j][6:12]
        w = Y[j][12:18]
        sign = Y[j][18]
        d, *t = pats[ix]
        xx = []
        for a, b, c, f in zip(*[iter(t)] * 4):
            if f:
                xx.append(
                    (
                        lin((3 * a, -b, c), (h, s, w)),
                        sc(sign * (b - c), (-1, -1, -1, 1, 1, 1)),
                    )
                )
        assert all(
            skew(x, y, l, k)
            for x, y in combinations(xx, 2)
            for l, k in combinations(range(3), 2)
        )
    print("Inconsistent with coefficient rank at most one:", len(cases))
    assert len(cases) == 192


if __name__ == "__main__":
    exact()
