"""A one-error decoder and independent exact checks. Standard Python, no packages.

Inputs are exact squared distances. Zero-based slots 6 and 7 are measurements
just like the first six. The caller never supplies the slot to the decoder.
"""
from fractions import Fraction
from itertools import combinations
from math import comb

ORDER = ("AB", "AC", "AD", "BC", "BD", "CD", "P", "Q")
SIGN = (1, -1, -1, -1, -1, 1, 1, 0)
WEIGHT = (7, -3, -5, -21, -35, 15, 0, 1)


def decode(received):
    if len(received) != 8:
        raise ValueError("Expected eight squared readings")
    row = list(map(Fraction, received))
    r = sum(c * x for c, x in zip(SIGN, row))
    s = sum(c * x for c, x in zip(WEIGHT, row))
    if not r and not s:
        return None, row
    hits = [i for i, (u, v) in enumerate(zip(SIGN, WEIGHT)) if u*s == v*r]
    if len(hits) != 1:
        raise ValueError("These residuals cannot come from one substitution")
    i = hits[0]
    row[i] -= r * SIGN[i] if i != 7 else s
    return i, row


def position(points, a):
    # The negative mark is zero. One unmatched A+ remains in the report.
    return tuple(points[0][j] + sum(t * q[j] for t, q in zip(a, points))
                 for j in range(len(points[0])))


def squared(p, q):
    return sum((x-y)**2 for x, y in zip(p, q))


def observe(points):
    # Use the seven comparisons from the Porch, then an eighth with no filler.
    splits = (("AC","BC"), ("AB","BC"), ("AC","CD"), ("BD","CD"),
              ("AB","AD"), ("BC","BD"), ("AB","CD"))

    def counts(label):
        return tuple(label.count(c) for c in "ABCD")

    tests = [(counts("AAAAAA"+a), counts("AAAAAA"+b)) for a,b in splits]
    tests.append(((1,7,0,0),(0,0,3,5)))
    assert all(sum(a) == sum(b) == 8 for a,b in tests)
    return [squared(position(points,a),position(points,b)) for a,b in tests]


def predict(a, b, edges):
    w = [x-y for x,y in zip(a,b)]
    return -sum(w[i]*w[j]*x for (i,j),x in zip(combinations(range(4),2), edges))


def main():
    if not __debug__:
        raise RuntimeError("Use assertions")
    points = ((0,0,0), (2,0,0), (0,3,0), (3,1,4))
    packet = observe(points)
    assert packet == [4, 9, 26, 13, 18, 29, 33, 597]
    print("Eight direct squares", packet)
    assert decode(packet) == (None, packet)
    # The Porch keeps the same seven entries but its long design parks four
    # pairs on A and then compares ABBD with CCCC. This is a different slot.
    porch_q = squared(position(points,(5,2,0,1)), position(points,(4,0,4,0)))
    porch = packet[:7] + [porch_q]
    assert porch_q == 186 and decode(porch) == (7, packet)
    porch_weights = (2,-4,1,-8,2,-4,0,1)
    assert sum(u*v for u,v in zip(SIGN,packet)) == 0
    assert sum(u*v for u,v in zip(porch_weights,porch)) == 0
    assert sum(u*v for u,v in zip(porch_weights,packet)) == 411
    print("Same first seven. Porch Q",porch_q,"and Dust Q",packet[7],"are both correct.")

    # Independent one-pair control. Repeat each edge three times.
    direct = [sum((x-y)**2 for x,y in zip(points[i],points[j])) for i,j in combinations(range(4),2)]
    assert direct == packet[:6]
    for i in range(18):
        triple = direct * 3
        triple[i] += 17
        fixed = [a if a == b else c for a,b,c in zip(triple[:6],triple[6:12],triple[12:])]
        assert fixed == direct
        assert [j for j in range(18) if triple[j] != fixed[j%6]] == [i]
    print("One-pair control found and repaired all 18 possible single changes of +17.")
    a = [(i,j,k,8-i-j-k) for i in range(9) for j in range(9-i) for k in range(9-i-j)]
    coords = {w:position(points,w) for w in a}
    assert len(set(coords.values())) == len(a) == 165
    reference = [(u,v,squared(coords[u],coords[v])) for u,v in combinations(a,2)]
    assert len(reference) == comb(165,2) == 13530
    cases = 0
    for i, original in enumerate(packet):
        for replacement in (0, -1, original+17, original-1, Fraction(1,17), 10**60):
            y = packet.copy()
            y[i] = replacement
            slot, clean = decode(y)
            assert slot == i and clean == packet
            cases += 1
        # Recheck the predictions from the actual repaired table for each slot.
        for u,v,d in reference:
            assert predict(u,v,clean[:6]) == d
        print(ORDER[i], "found and repaired. All", len(reference), "squared distances restored.")
    print(cases, "single substitutions and the unchanged packet passed.")

    # A collapsed geometry is also in scope.
    flat = observe(((0,), (0,), (0,), (0,)))
    assert decode(flat) == (None, flat)
    for i in range(8):
        y = flat.copy()
        y[i] = 17
        assert decode(y) == (i, flat)

    # Losing one value and replacing it without a flag are different problems.
    unit = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
    x = observe(unit)
    y = observe(unit[:3] + ((-1,0,0,0),))
    assert x == [2,2,2,2,2,2,4,84] and y == [2,2,4,2,2,2,6,94]
    received = x.copy()
    received[2] = y[2]
    diff = lambda a,b: [i for i in range(len(a)) if a[i] != b[i]]
    assert diff(received[:7],x) == [2] and diff(received[:7],y) == [6]
    assert decode(received) == (2,x)
    print("Seven ambiguous squares", received[:7], "resolved by the eighth.")

    # Two substitutions can mimic a single error from a different geometry.
    received[6] = y[6]
    assert diff(received,x) == [2,6] and decode(received) == (7,y)
    print("Boundary confirmed. Two changes can mimic one change to another packet.")


if __name__ == "__main__":
    main()
