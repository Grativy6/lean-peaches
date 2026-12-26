"""Hold the visible table fixed. Fill in just one hidden column of agreement flags."""
from itertools import product,combinations
from collections import Counter

def cost(t,d):
    for n in range(t+1):
        for lines in combinations(range(t),n):
            mask=sum(1<<j for j in lines)
            if all(mask&r for r in d):return n
    return None

def check(b,x):
    if not b:raise ValueError(x)

def scan():
    n=work=0
    groups=Counter()
    for k in range(4):
        for m in range(1,5):
            for rows in product(range(1<<k),repeat=m):
                n+=1
                found=set()
                # The last bit is a single unavailable line.
                for bits in product([0,1],repeat=m):
                    found.add(cost(k+1,[r|(b<<k) for r,b in zip(rows,bits)]))
                    work+=1
                limit=cost(k+1,[r if r else (1<<k) for r in rows])
                expected=set(range(1,limit+1))
                if 0 in rows:expected.add(None)
                check(expected==found,(rows,found))
                groups[(m,k,0 in rows,limit)]+=1
    print(n,'fixed visible grids,',work,'full grids. No gaps.')
    print('Three visible lines and four quotes')
    for (m,k,match,limit),count in sorted(groups.items()):
        if (m,k)==(4,3):print('visible match',match,'upper',limit,'sheets',count)
    for k,rows in [(3,[1,2,4]),(3,[1,2,4,0]),(3,[0,0,0])]:
        scores=Counter(cost(k+1,[r|(b<<k) for r,b in zip(rows,bits)])
                       for bits in product([0,1],repeat=len(rows)))
        print(rows,'histogram',dict(scores))
if __name__=='__main__':scan()
