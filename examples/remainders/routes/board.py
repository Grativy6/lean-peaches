"""Synthetic input for a local CLEAN receipt. All states have the same counts."""
import json
from check import assigned, counts, subsets


def board(n=6):
    keys = ["price", "ids", "first"]
    states = []
    names = range(n)
    for i, target in enumerate(subsets(names)):
        if not target:
            continue
        f = [a if a in target else min(target) for a in names]
        rows = assigned(f)
        table = [len(counts(rows, g)) for g in subsets(names)]
        assert table == [n] + [1]*n + [0]*((1 << n)-n-1)
        answer = dict(price=str(len(target)), ids=" ".join(str(x+1) for x in sorted(target)),
                      first="required" if 0 in target else "optional")
        states.append(dict(id="s"+str(i), reading=" ".join(map(str,table)), answers=answer))
    return dict(questions=keys, states=states)


if __name__ == "__main__":
    print(json.dumps(board(),separators=(",",":")))
