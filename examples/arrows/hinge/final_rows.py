from frames import *
from math import gcd
from assignments import results
from replay import signs


def read(p=10009):
    b = [list(map(int, l.split())) for l in open("set3")]
    phi = next(i for i in range(p) if not (i * i - i - 1) % p)
    projections = sorted(
        {
            tuple((x[i] + phi * x[i + 3]) % p for i in range(3)): x
            for x in gaps(H) | {(0,) * 6}
        }.items()
    )
    for s in open("r3"):
        r, m, t, k = map(int, s.split())
        _, d, *B = b[r]
        A = [tuple(B[i : i + 8]) for i in range(0, 40, 8)]
        q = lin([(m // (3**i)) % 3 for i in range(5)], A)
        w = add(q[:6], sc(d, projections[t - 1][1]))
        i = 6 if q[6] else 7
        j = 13 - i
        V = [
            sub(sc(q[i], v[:6]), sc(v[i], w)) + (q[i] * v[j] - v[i] * q[j],) for v in A
        ]
        d = d * q[i]
        g = gcd(d, *(u for v in V for u in v)) * (1 if d > 0 else -1)
        d = d // g
        V = tuple(divide(v, g) for v in V)
        yield r, m, t, d, V


if __name__ == "__main__":
    lines = list(read())
    unique = {(d, v) for *_, d, v in lines}
    print("Parameterizations", len(lines), "distinct ordered records", len(unique))
    assert len(lines) == 1694 and len(unique) == 538
    for d, v in unique:
        assert sorted(a[-1] for a in v) == [-d, 0, 0, 0, d]
        assert len(results(v, d)) == 1
        for x in signs(v, d):
            if x[6] == 0:
                assert sc(2, sq(x[:6])) != sc(d * d, (6, -3))
    print("No point at the T radius with zero outside coefficient.")
