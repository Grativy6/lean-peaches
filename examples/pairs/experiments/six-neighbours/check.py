"""Start with every allowed file. Pass its count and serial number to all smaller families."""
from itertools import product,combinations
from collections import Counter
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from compare import run
ten=tuple(sorted(n for k in range(2,10) for n in range(k+1,91)
                 if sum(comb(n,i)for i in range(k+1)).bit_count()==1))
weight=tuple(sorted((1<<a)+(1<<b)for a,b in combinations(range(5),2)))
domains=[(3,1,tuple(range(8))),(4,1,tuple(range(16))),(7,1,ten),
         (4,2,tuple(range(16))),(5,3,weight)]+[(k,1,tuple(range(1<<k))) for k in range(3)]

def words(n,e,xs):
    size=1<<len(xs)
    counts,first,total=[0]*size,[0]*size,[0]*size
    for f in product((0,1,2),repeat=n):
        if f.count(2)>e:continue
        # Ternary digits in display order. Serial 0 is reserved for failure.
        code=0
        for digit in f:code=3*code+digit
        code+=1
        m=sum(1<<j for j,x in enumerate(xs)
            if sum(a!=2 and a!=((x>>i)&1)for i,a in enumerate(reversed(f)))<=1)
        counts[m]+=1
        first[m]=first[m] or code
        total[m]+=code
    # Sum over supersets, treating one position in the family mask at a time.
    for i in range(len(xs)):
        b=1<<i
        for m in range(size):
            if not m&b:
                counts[m]+=counts[m+b]
                total[m]+=total[m+b]
                if first[m+b] and (not first[m] or first[m]>first[m+b]):first[m]=first[m+b]
    return counts,first,total
def build():
    for k,(n,e,xs) in enumerate(domains):
        counts,first,total=words(n,e,xs)
        bad=[0]*len(first)
        for m,c in enumerate(counts):
            if not c:
                # Every proper obstruction omits at least one member.
                less=[bad[m^b]for i in range(len(xs))if m&(b:=1<<i) and bad[m^b]]
                bad[m]=min(less,key=lambda u:(u.bit_count(),u),default=m)
            yield k,m,c,first[m],total[m],bad[m].bit_count(),bad[m]

def control(rows):
    assert len(rows)==133398
    for k,(n,e,xs) in enumerate(domains):
        data=[r for r in rows if r[0]==k]
        assert len(data)==1<<len(xs)
        assert data[0][2]==sum(comb(n,j)*2**(n-j) for j in range(min(n,e)+1))
        irreducible=Counter(r[-2]for r in data if r[1]==r[-1] and r[1])
        print('Domain',k,'width',n,'blank cap',e,'families',len(data),'feasible',
              sum(r[2]>0 for r in data),'minimal obstructions',dict(sorted(irreducible.items())))
        for _,m,c,f,t,length,b in data:
            assert (not c)==(not f)==(not t)==bool(length)==bool(b)
            assert b&m==b and (not b or data[b][-1]==b)
            if c:
                digits=[(f-1)//3**i%3 for i in range(n)]
                assert f<=3**n and digits.count(2)<=e
                assert all(sum(a!=2 and a!=(x>>i&1) for i,a in enumerate(digits))<=1
                           for j,x in enumerate(xs)if m>>j&1)
        if e==1:assert set(irreducible)<={2,4,6}
        if k==0:
            assert data[126][-1]==126
            assert all(data[126^(1<<i)][2] for i in range(1,7))
        if k==2:
            crit={tuple(x for j,x in enumerate(xs)if m>>j&1)
                  for _,m,_,_,_,l,b in data if m==b and l>2}
            assert crit=={(7,11,13,17),(5,9,15,19),(5,11,17,23),(11,13,17,23)}
            print('PASS ten rows, all minimal failures beyond pairs',sorted(crit))
        if k==3:
            sample=sum(1<<i for i in [3,4,6,7,8,9,11,12])
            assert data[sample][-1]==sample and irreducible[8]==24
            print('CONTROL eight originals may be needed already at two blanks.')
        if k==4:
            assert data[1023][-1]==1023
            print('CONTROL ten rows of weight two defeat the test of six at three blanks.')
    print('PASS 001 to 110 fail together but every deletion works')

card=dict(run='Six neighbours · Can they all explain one file?',date='27 Dec 2026',
 question='A group of possible originals may each have made one copying error. How many originals must we check together?',
 scope='One common binary file. One shared blank and one visible error per row in the main theorem. Other blank caps are separate controls. Every subset of each listed population including the empty one.',
 python='Generate every admissible file. Sum its contributions over subfamilies and trace a smallest failing deletion.',
 rust='Choose holes for each family. A visible centre is at most one change from the first row. Test these neighbours, then visit families by size to retain minimal failures.',
 shared='Equal width, one common set of visible positions, individual visible error budgets, row order, file numbering and canonical tie rule.',
 finding='Six suffice and are needed at one blank. The original ten rows have four minimal failures larger than pairs, each of size four. Two blanks can require eight.',
 breakdown='133,398 family cases across eight populations or blank budgets. Each records file count, least serial, sum of serials and a smallest incompatible group.',
 limits='The formal theorem covers one common blank. The eight- and ten-row controls change the budget. A shared file only shows compatibility. It cannot identify a particular source.',
 receipt='python3 -B check.py · inputs.json · CARD.md')
if __name__=='__main__':run(__file__,card,build,control,2)
