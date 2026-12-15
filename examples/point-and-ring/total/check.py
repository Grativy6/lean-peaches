"""Recompute the arithmetic on all total/split pairs with integer cutoffs."""
from collections import Counter
from pathlib import Path
import json
import re


def cutoff(total, d):
    # For a positive total this is the first rejected nonnegative cap.
    return (995499 - 150*total - d)**2 // (21747000*total)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    rows, counts, improvements = [], Counter(), 0
    tested = 1  # The zero total passes both rules at every finite cap.
    for b in range(1,401):
        new = cutoff(b,0)
        changed = []
        for d in range(b//2 + 1):
            tested += 1
            old = cutoff(b,d)
            assert 0 <= new-old <= 1
            if old != new:
                changed.append(d)
                improvements += new-old
            if b == 137:
                for n in (317,318,319):
                    counts[n,'first'] += n < old
                    counts[n,'total'] += n < new
        if changed:
            assert changed == list(range(changed[0],b//2+1))
            rows.append([b,new-1,changed[0]])
    page = Path(__file__).with_name("index.html").read_text(encoding="utf8")
    assert rows == json.loads(re.search(r"const list = (\[.*\]);",page).group(1))
    assert (tested,len(rows),improvements)==(40401,17,940)
    answers = [(n,counts[n,'first'],counts[n,'total']) for n in (317,318,319)]
    assert answers == [(317,69,69),(318,60,69),(319,0,0)]
    print(tested,"splits,",len(rows),"exceptions,",improvements,"additional passing triples")
    print("Cap, original, total-only at 137:", answers)
