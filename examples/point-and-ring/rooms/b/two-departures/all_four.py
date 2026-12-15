"""At four links, replay the encoder on one representative of every
two-departure answer class. Use no known losses, Alice, then Alice and Ben.
Any choice of first names is isomorphic by relabeling the roster.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path
from direct import individuals
from refresh import Upgrade, project, answer
from price import count


def run(m):
    # Each per-person mask answers *every* live-link query for that person.
    # For an interval I its support is read off from those masks directly.
    masks = [row for row,_ in individuals(4)]
    cells = [[(1 << (j+1))-(1 << i) for i in range(j+1)] for j in range(4)]
    seen = set()
    all_old = set()
    total = 0
    for xs in product(masks, repeat=m):
        if m == 4:
            a,b,c,d = xs
            code = ((a|b) << 80) + ((a|c) << 64) + ((a|d) << 48)
            code += ((b|c) << 32) + ((b|d) << 16) + (c|d)
        else:
            a,b,c = xs
            code = a << 32 | b << 16 | c
        if code == 0 or code in seen:
            continue
        seen.add(code)
        raw = tuple(tuple(sum(1 << who for who, signal in enumerate(xs) if signal >> live & 1)
                          for live in layer) for layer in cells)
        prior = project(raw,1)
        all_old.add(prior)
        for gone in [0,1,3]:
            book=Upgrade(prior,m,1,gone)
            tag=book.encode(raw)
            assert 0<=tag<book.size
            after=book.decode(tag)
            assert after==project(raw,2-gone.bit_count(),gone)
            # Cycle through all 16 masks and always check a complete
            # two-departure outcome against the individual masks.
            live=total%16
            expected=bool((c if m==3 else c|d)>>live & 1)
            assert answer(after,live,3^gone)==expected
            total+=1
    assert len(seen)==count(4,m,True)
    assert len(all_old)==(3779 if m==3 else 6893)
    print(m, "people", len(all_old), "original patterns", len(seen), "refined patterns",
          total, "label round trips and direct spot checks", flush=True)


if __name__=="__main__":
    run(3)
    run(4)
    for name in ["all_four.py","refresh.py","price.py","direct.py"]:
        print(name,sha256(Path(__file__).with_name(name).read_bytes()).hexdigest())
