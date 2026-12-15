"""Direct checks of the coordinator's combined policy.
Multiple suppliers may back a turn, all sources have nonempty initial logs.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys

BOARD = Path(__file__).resolve().parents[2]/"shared"
sys.path.insert(0,str(BOARD))
import contributors as book

assert Path(book.__file__).resolve()==(BOARD/"contributors.py").resolve()
C = book.C
V = sorted(set(C)-{0})
assert len(V)==156


def direct():
    intervals=[(1<<r)-(1<<(l-1)) for l,r in book.CHANNELS]
    def mask(live):
        return sum(1<<i for i,x in enumerate(intervals) if x & live==x)
    tests=[mask(live)&~drop for live in range(16) for drop in [0]+[1<<i for i in range(10)]]
    answers=[sum(1<<i for i,q in enumerate(tests) if q&raw) for raw in range(1024)]
    assert len(tests)==176 and len(set(answers))==157
    assert all(answers[x]==answers[C[x]] for x in range(1024))
    # All possible surviving raw lists times all possible additions.
    for x in range(1024):
        for y in range(1024):
            assert answers[x|y]==answers[C[x]|C[y]]
            assert C[x|y]==C[C[x]|C[y]]
    print("1048576 pairs of raw masks, all 176 answers and merged labels agree")
    for n, expected in [(2,24336),(3,76512),(4,194136),(137,631349334530)]:
        labels=book.Labels(n)
        assert labels.total==expected
        print("unchanged", n, "sources",labels.total,"patterns",labels.bits,"bits")
    labels=book.Labels(3)
    example=[657,657,1]
    other=[657,657,16]
    assert labels.encode(example)==labels.encode(other)
    assert answers[1]!=answers[16]
    print("same three-person label",labels.encode(example),"opposite after first two leave")


def renewal():
    # Given each old pattern, count the different answers with two potential
    # departures. The three possible last survivors have individual records a,b,c.
    before,one,two=Counter(),Counter(),Counter()
    for c in V:
        feasible_c=set()
        for b in V:
            feasible_bc=set()
            bc=C[b|c]
            for a in V:
                key=(bc<<20) | (C[a|c]<<10) | C[a|b]
                before[key]+=1
                feasible_bc.add(key)
            feasible_c.update(feasible_bc)
            one.update(feasible_bc)
        two.update(feasible_c)
    assert len(before)==len(one)==len(two)==76512
    # Independent count for the most ambiguous report. Every two people
    # together cover all singletons iff their sets of missing links are disjoint.
    single=sum(1<<i for i,(l,r) in enumerate(book.CHANNELS) if l==r)
    peak=single*(1+(1<<10)+(1<<20))
    omissions=Counter(single&~v for v in V)
    expected=(sum(omissions[a]*omissions[b]*omissions[c] for a,b,c in product(omissions,repeat=3)
                    if not(a&b or b&c or a&c)),
              sum(omissions[b]*omissions[c] for b,c in product(omissions,repeat=2) if not b&c),
              len(V))
    print("independent all-singletons counts",expected)
    for h,table in enumerate((before,one,two)):
        k=max(table.values())
        assert k==expected[h]==table[peak]
        print(h,"known departures, total pairs of old and new reports",sum(table.values()),
              "worst",k,"extra bits",(k-1).bit_length())


if __name__=="__main__":
    direct()
    renewal()
    for p in [BOARD/"contributors.py",Path(__file__)]:
        print(p.name,sha256(p.read_bytes()).hexdigest())
