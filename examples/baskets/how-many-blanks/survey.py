"""Try every hidden block. Keep quote ordering and visible comparisons fixed."""
from itertools import product,combinations
from collections import Counter

def smallest(width,rows):
    if 0 in rows:return None
    for j in range(width+1):
        for choice in combinations(range(width),j):
            mask=sum(1<<x for x in choice)
            if all(x&mask for x in rows):return j
    raise ValueError('missing price')

def scan():
    total=sheets=0
    for v in range(4):
        for h in range(1,5):
            if v+h>5:continue
            for m in range(1,5):
                if (v+h)*m>16:continue
                for rows in product(range(1<<v),repeat=m):
                    sheets+=1
                    dirty=[r for r in rows if r]
                    z=m-len(dirty)
                    minimum=smallest(v,dirty)
                    u=minimum+min(h,z)
                    actual=Counter()
                    for values in product(range(1<<h),repeat=m):
                        total+=1
                        actual[smallest(v+h,[p|(q<<v) for p,q in zip(rows,values)])]+=1
                    expect=set(range(1,u+1))
                    if z:expect.add(None)
                    if expect!=set(actual):raise ValueError((v,h,m,rows,expect,actual))
                    if rows==(1,2,0,0) and v==2:
                        print('two visible failures and two survivors, hidden',h,dict(actual))
    print('PASS',sheets,'fixed visible menus with hidden counts and',total,'full fillings.')
if __name__=='__main__':scan()
