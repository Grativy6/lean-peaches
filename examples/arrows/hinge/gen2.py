from gen import *
import json

tables = types()


def data(n, files):
    stat = Counter()
    seen = set()
    for zs in json.load(open(f"poss{n}.json")):
        k = len(zs)
        for J, d, C in tables[k]:
            if C and any(lin(C, zs)):
                continue
            r = min(k, 3)
            z = tuple(lin(v[:r], zs[:r]) + sc(D, v[r:]) for v in J)
            if d < 0:
                z = tuple(map(neg, z))
                d = -d
            g = gcd(d * D, *(i for v in z for i in v))
            z = tuple(sorted(divide(v, g) for v in z))
            t = d * D // g
            key = t, z
            if key in seen:
                continue
            seen.add(key)
            stat["basis"] += 1
            if any(not any(v[6:]) and sq(v[:6]) != sc(t * t, L) for v in z):
                continue

            stat[k] += 1
            f = files[r]
            print(n, t, *(i for v in z for i in v), file=f)
    print(n, stat)


if __name__ == "__main__":
    with open("set2", "w") as f, open("set3", "w") as g:
        for n in [1, 5, 6, 10]:
            data(n, {2: f, 3: g})
