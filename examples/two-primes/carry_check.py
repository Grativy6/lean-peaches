"""Check every starting observation by probing costs at the endpoints.

This uses increasing prices. CLEAN removes redundant rows from a complete list.
Both methods are checked with the local characterization in Continuation.lean.
"""
from collections import defaultdict
from itertools import combinations, product

from change import board, view
from visits import sender_view


def verdict(rows, dest=None):
    costs = {}
    for price, stop, label in rows:
        total = price + (0 if dest is None else abs(stop-dest))
        costs[label] = min(total, costs.get(label, total))
    order = sorted((p,v) for v,p in costs.items())
    if not order:
        return None
    p,v = order[0]
    split = order[1][0] if len(order)>1 else None
    # When a tie begins immediately, no particular value is ever forced.
    return p, (v if p != split else None), split


def short(rows):
    kept = []
    for row in sorted(set(rows)):
        price, stop, label = row
        prior = {v for p,s,v in kept if p + abs(s-stop) <= price}
        if len(prior)<2 and label not in prior:
            kept.append(row)
    return kept


def extend(rows, stages):
    for options in stages:
        rows = [(p+abs(stop-y),y,value) for p,stop,value in rows for y in options]
    return verdict(rows)


def groups(target):
    out = defaultdict(list)
    for state in board()["states"]:
        a = state["answers"]
        out[view(state)].append((int(a["move"]), int(a["now"]), a[target]))
    return out


def run():
    for key, goal in (("then",149),("now",147),("history",167)):
        pockets = groups(key)
        assert len(pockets)==39 and sum(map(len,pockets.values()))==866
        size = 0
        for full in pockets.values():
            kept = short(full)
            assert verdict(kept)==verdict(full)
            assert all(verdict(kept,z)==verdict(full,z) for _,z,_ in full)
            # Removal of any retained row changes the verdict at its own stop.
            for i,(_,stop,_) in enumerate(kept):
                assert verdict(kept,stop)!=verdict(kept[:i]+kept[i+1:],stop)
            size += len(kept)
        assert size==goal
        print(key, size, "retained from 866 across 39 observations")

    p = groups("then")["+-+", "green", "quiet"]
    assert verdict(p,74)==(35,"39",44)
    assert verdict(sorted(p)[:2],74)==(44,"30",53)
    assert short(p)==[(0,30,"30"),(9,30,"39"),(35,74,"39")]

    # Exhaust the restricted named futures up to two additional visits.
    start = groups("now")["+--","green","quiet"]
    assert len(start)==16
    data = sender_view()["states"]
    def labels(field):
        return [[int(r["answers"]["source"]) for r in data
                 if r["reading"]=="+--" and r["answers"][field]==key]
                for key in ("quiet","p7","green")]
    tests = [()]
    for n, expected in enumerate([2,3,4]):
        if n:
            tests.extend(product(*[labels(s) for s in ("first","second")[:n]]))
        truth = [extend(start, seq) for seq in tests]
        for count in range(expected+1):
            winners = [part for part in combinations(start,count)
                       if all(extend(part,seq)==answer for seq,answer in zip(tests,truth))]
            if winners:
                break
        assert count == expected and len(winners)==1
        print(n, "additional visits, minimum", count, "using",sorted(winners[0]))
    assert extend(start, (labels("first")[1],))==(21,None,21)
    assert extend(start, (labels("first")[0],labels("second")[0]))==(3,"32",11)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    run()
