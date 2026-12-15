"""Count observer views in increasing order of interval length.
This enumerates distinct return-path summaries directly, without the
permutation-orbit calculation in rosters.rs.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import sys
from reader import Line

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"shared"))
import contributors as old


def bits(count):
    return (count-1).bit_length()


def independent_three(line,core):
    # Three post-departure views. A new direct record is visible in
    # precisely the views where shorter routes do not already suffice.
    steps = []
    for pair in sorted(line.edges,key=lambda e:e[1]-e[0]):
        flag = line.bit[pair]
        needs = bytes(int(bool(core[x|flag]&flag)) for x in range(1024))
        moves = []
        for need in range(8):
            by_view = {}
            for suppliers in range(8):
                seen = sum(1<<j for j in range(3) if suppliers&~(1<<j))
                result = seen & need
                by_view[result] = suppliers | by_view.get(result,0)
            moves.append([(flag*(mask&1),flag*((mask>>1)&1),flag*(mask>>2),can)
                          for mask,can in by_view.items()])
        steps.append((needs,moves))

    groups=Counter()
    def visit(step,a,b,c,nonempty):
        needs,moves=steps[step]
        code=needs[a]+2*needs[b]+4*needs[c]
        if step==9:
            for x,y,z,can in moves[code]:
                if nonempty|can==7:
                    groups[(old.C[a|x]<<20)|(old.C[b|y]<<10)|old.C[c|z]]+=1
        else:
            for x,y,z,can in moves[code]:
                visit(step+1,a|x,b|y,c|z,nonempty|can)
    visit(0,0,0,0,0)
    return groups


def any_roster(weights):
    # The old three-source label records the nominal reduced views.
    # Group tuples of three individual lists by those views and count
    # their refinements when all subsets of contributors are eligible.
    named,clock=Counter(),Counter()
    for a,b in product(weights,repeat=2):
        ab=old.C[a|b]
        w=weights[a]*weights[b]
        for c,n in weights.items():
            key=(old.C[b|c]<<20)|(old.C[a|c]<<10)|ab
            named[key]+=1
            clock[key]+=w*n
    return named,clock


def run():
    for n in range(1,5):
        line=Line(n)
        n0=len(set(line.reach(x) for x in range(1,1+line.names)))
        n1=len(set(line.essential(x) for x in range(1,1+line.names)))
        print(n,"links, all clocks, nonempty pooled counts at zero or one ignored turn",n0,n1)
    line=Line(4)
    core=[line.essential(x) for x in range(1024)]
    assert all(old.C[i]==old.C[core[i]] for i in range(1024))
    sizes=Counter(old.C[v] for v in set(core) if v)
    assert len(sizes)==156 and sum(sizes.values())==883 and max(sizes.values())==37
    print("pooled nominal",len(sizes),"clock",sum(sizes.values()),"largest",sizes.most_common(1))
    rich=independent_three(line,core)
    any_nominal,any_clock=any_roster(sizes)
    assert rich.keys()==any_nominal.keys()==any_clock.keys()
    assert len(rich)==76512 and sum(rich.values())==6031000 and max(rich.values())==3751
    assert sum(any_nominal.values())==156**3 and sum(any_clock.values())==883**3
    peak=657*((1<<20)+(1<<10)+1)
    for name,groups in [("clock",rich),("eligibility",any_nominal),("both",any_clock)]:
        total=sum(groups.values())
        price=max(groups.values())
        assert groups[peak]==price
        print(name,total,"profiles",bits(total),"fresh bits",price,"worst refinements",
              bits(price),"extra bits",sum(x==price for x in groups.values()),"maximal groups")
    # Independent count on the all-singletons peak.
    missing=Counter((657&~name) for name in sizes)
    missing_clock=Counter()
    for name,weight in sizes.items():
        missing_clock[657&~name]+=weight
    for table,g in [(missing,any_nominal),(missing_clock,any_clock)]:
        assert sum(table[x]*table[y]*table[z] for x,y,z in product(table,repeat=3)
                   if not (x&y or x&z or y&z))==g[peak]
    print("singleton omission checks passed")

if __name__=="__main__":
    run()
