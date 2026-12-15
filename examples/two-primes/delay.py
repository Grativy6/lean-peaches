"""Seven stops, the same prime observations, and an arbitrarily late first failure."""
import argparse
from itertools import product
import json

from change import board as original


def stops(k):
    m = 30 + 1463*k
    return (10, 3*m+4), (13, m+10, m+11, m+22, 3*m)


def photo(d):
    # Direct dot counts. Signs and schedules are checked separately in Lift.lean.
    result = []
    for p in (7, 11, 19):
        row = tuple(sum((y*y-x**3 + d*d*x) % p == 0 for y in range(p)) for x in range(p))
        result.append((row, tuple(row[(d*u) % p] for u in range(p))))
    return tuple(result)


def board(k):
    green, quiet = stops(k)
    fields = {"position": "Stop at visit two", "paid": "Travel through the second stop",
              "second": "Which number at visit two?"}
    return {"questions": list(fields), "subjects": fields, "states": [
        {"id": f"{a}-{b}", "reading": "--- Green Quiet", "answers": {
            "second": str(b), "position": str(b), "paid": str(abs(a-b))}}
        for a,b in product(green,quiet)]}


def cost_table(positions, choices):
    """For each possible starting stop, work back from a finite suffix."""
    costs = {j: 0 for j in positions}
    for allowed in reversed(choices):
        costs = {i: min(abs(i-j) + costs[j] for j in allowed) for i in positions}
    return costs


def predicted(k, word):
    m = 30 + 1463*k
    swaps = lambda prev: sum(a != b for a,b in zip((prev,)+word,word))
    g, q = swaps(True), swaps(False)
    return [3*g, min(4*g,3*g+3*m-12), 3*q,
            *(0 if q == 0 else 3*q+i-3 for i in (m,m+1,m+12)),
            min(4*q,3*q+3*m-13)]


def check():
    g0, q0 = stops(0)
    prefixes = {(int(x["answers"]["then"]), int(x["answers"]["now"])) for x in original()["states"]
                if x["reading"] == "---" and x["answers"]["first"] == "green"
                and x["answers"]["second"] == "quiet"}
    assert prefixes == set(product(g0,q0))
    visible = [photo(x) for x in g0+q0]
    for k in (0, 1, 2):
        m = 30+1463*k
        g, q = stops(k)
        assert visible == [photo(x) for x in g+q]
        for n in range(10):
            for word in product([False,True],repeat=n):
                result = cost_table(g+q, [g if x else q for x in word])
                assert list(result.values()) == predicted(k,word)
        # An independent forward computation keeps *every* original label at
        # each possible location. No pruning across answers or destinations.
        costs = {x: {x:min(abs(x-y) for y in g)} for x in q}
        failure = 2*m-6
        for n in range(failure+1):
            cheapest = sorted((min(v.values()),x) for x,v in costs.items())
            assert cheapest[0] == (3*n+3,13)
            if n < failure:
                assert cheapest[1][0] == min(costs[3*m].values())
            else:
                assert cheapest[1] == (8*m-21, m+10)
                assert min(costs[3*m].values()) == 8*m-20
                print("lift", k, "first failure", n, "full", cheapest[:2],
                      "shortcut alternative", min(costs[3*m].values()))
                break
            allowed = g if n%2 == 0 else q
            costs = {x: {j:min(v+abs(i-j) for i,v in fees.items()) for j in allowed}
                     for x,fees in costs.items()}
    print("All 3,069 short words and three alternating runs agree.")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--board", type=int, metavar="K", help="Emit the seven-stop board at a nonnegative lift")
    args=p.parse_args()
    if args.board is not None:
        if args.board<0:
            p.error("Supply a nonnegative lift")
        print(json.dumps(board(args.board),indent=2))
    elif not __debug__:
        p.error("Keep assertions enabled")
    else:
        check()
