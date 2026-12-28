"""Literal named votes, crossed seating, unlabeled set partitions and mixed sources."""
from collections import Counter
from itertools import product,combinations
from compare import run,stream

def partitions(n):
    # All partitions once, in first-occurrence order.
    def rec(labels,hi):
        if len(labels)==n:yield labels;return
        for j in range(hi+2):yield from rec((*labels,j),max(j,hi))
    yield from rec((0,),0)
def boards(n,r,k,i,b):
    # Start i. First k chosen voters unrestricted. At least one reliable vote survives.
    seats=[(i+j)%n for j in range(r)]
    for free in product([0,1,2],repeat=k):
        for honest in product([0,b],repeat=r-k):
            if not any(honest):continue
            v=[0]*n
            for j,x in zip(seats,free+honest):v[j]=x
            yield tuple(v)
def crossed(n,r,i,j):
    # Report leader i and the followers after j. Can this be a legal mismatch?
    followers=[(j+t)%n for t in range(1,r)]
    return i!=j and i not in followers

def key(c):
    return sum(v*10**i for i,v in enumerate(c))

def build():
    for n in range(2,10):
        roster=range(n)
        edges=list(combinations(roster,2))
        schemes=[]
        for lab in partitions(n):
            take=sum(1<<e for e,(x,y)in enumerate(edges)if lab[x]==lab[y])
            vals=Counter(lab).values()
            schemes.append((lab,key(lab),take,len(vals),min(vals),max(vals)))
        for r in range(2,n+1):
            # Compare the two physical models before reducing them to partitions.
            seating=sum(1<<e for e,(i,j)in enumerate(edges)
                        if crossed(n,r,i,j)or crossed(n,r,j,i))
            votes=set()
            for k in range(1,r):
                plus=[set(boards(n,r,k,i,1))for i in roster]
                minus=[set(boards(n,r,k,i,2))for i in roster]
                vote=0
                for i in roster:
                    assert not plus[i]&minus[i]
                for e,(i,j)in enumerate(edges):
                    common=len(plus[i]&minus[j])
                    assert common==len(plus[j]&minus[i])
                    if common:vote|=1<<e
                    ways=crossed(n,r,i,j)+2*crossed(n,r,j,i)
                    yield 0,n,r,k,i,j,len(plus[i]),common,ways
                votes.add(vote)
            assert len(votes)==1
            ban=votes.pop()
            approved=[[],[]]
            best={}
            for lab,code,merged,L,least,most in schemes:
                v=int(not merged&ban)
                s=int(not merged&seating)
                yield 1,n,r,code,0,0,L,least,most,v,s
                if v:
                    approved[0].append((lab,L))
                    best[L]=max(best.get(L,0),least)
                if s:approved[1].append((lab,L))
            A,B=[min(L for c,L in group)for group in approved]
            first,second=[[c for c,L in g if L==m]for g,m in zip(approved,[A,B])]
            risks=[]
            for a in first:
                for b in second:
                    same={(a[i],b[i]):i for i in roster}
                    assert len(same)==n
                    skip=pairs=0
                    targets=set()
                    for x,y in product(roster,repeat=2):
                        z=same.get((a[x],b[y]))
                        if z is None:skip+=1
                        elif z not in (x,y):
                            targets.add(z)
                            pairs+=1
                    risks.append(len(targets))
                    yield 2,n,r,key(a),key(b),0,A*B-n,skip,pairs,sum(1<<i for i in targets)
            for m in roster:
                yield 3,n,r,m+1,0,0,A,B,best.get(m+1,0),min(risks)

def control(rows):
    hist=Counter(x[0]for x in rows)
    tests={x[:6]:x[6:]for x in rows if x[0]!=1 or x[1]==4}
    print('PASS cases',sorted(hist.items()))
    for row in rows:
        kind,n,r,k,i,j,*v=row
        if kind==0:assert bool(v[1])!=bool(v[2])
        if kind==1:assert bool(v[3]and v[4])==(v[0]==n)
        if kind==2:
            if 2<=n+1-r<=n//2:assert v[3].bit_count()>=n-2
            else:assert not v[3]
    assert tests[1,4,3,1100,0,0]==(2,2,2,1,0)
    assert tests[1,4,3,1010,0,0]==(2,2,2,0,1)
    assert tests[2,4,3,1100,1010,0]==(0,0,4,15)
    assert tests[3,4,3,2,0,0]==(2,2,2,4)
    assert tests[3,5,3,1,0,0]==(1,5,5,0)
    assert tests[3,7,5,3,0,0]==(3,4,2,5)
    assert tests[3,9,6,3,0,0]==(3,5,3,7)
    print('PASS opposite pair constraints including the four-name and five-name threshold')
    print('REJECT two labels of size two are interchangeable. AB/CD and AC/BD pass opposite tests.')
    print('REJECT treating a valid label pair as evidence of one draw. Votes from A and a review label from D imitate B.')
    print('PASS seven names, five seats. At least five possible third names. Three vote labels can leave two names apiece.')

spec=dict(run='Two labels · Room A · #162 × #163',date='28 Dec 2026',
 question='If two offices can each do their job with a partial label for the leader, what do the labels reveal together?',
 scope='Named circular draws. The first k seats are unrestricted, the final t+1 reliable with at most t absent. The seating reviewer sees a leader and the other sees the ordered follower block. Their messages have no vote information.',
 python='Generate all possible named boards and literal lists of followers. Test each partition, then try mixed source names directly on the joint table for every pair of minimum labelings.',
 rust='Count common boards by intersections of role sets. Build classes from subsets of unassigned names and test circular distances. Compute minimum label counts, privacy and splice exposure by capacity and class sizes.',
 shared='Same clockwise order, named positions, alphabet counting convention and fixed reported leader within each desk. Both calculations and the proofs were prepared in Room A.',
 finding='All distinct pairs of leaders must be distinguished at one desk or the other. Joined labels recover the name if both refer to the same leader. Mixing draws can imitate a third person.',
 breakdown='Every pool from two through nine, each smaller or equal panel with at least two seats, all permissible role counts, all set partitions, every pair of minimum labelings and all positive vote label budgets through pool size.',
 limits='Separate formal claims and finite census. The review partition can be used on both sides by comparing labels. The enumeration does not list all two-code review protocols. A label alone and a label plus the actual votes expose different information.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,6)
