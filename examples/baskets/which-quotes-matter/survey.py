"""Do the literal per-view tests before using a criterion for the smallest copy."""
from itertools import product
from collections import Counter

def partitions(n):
    if not n:
        yield ()
        return
    for p in partitions(n-1):
        for j in range(max(p,default=-1)+2):yield p+(j,)

def representatives(rows,tags):
    return [sum(1<<j for j,b in enumerate(rows) if tags[i]==tags[j] and a&b==b)
            for i,a in enumerate(rows)]

def possible(rows,tags,t,h):
    # Each bit in a returned set names a quote matching that entire view.
    live=set()
    for hidden in product(range(1<<h),repeat=max(tags,default=-1)+1):
        d=[x|(hidden[g]<<t) for x,g in zip(rows,tags,strict=True)]
        for view in range(1<<(t+h)):
            fits=sum(1<<i for i,x in enumerate(d) if not view&x)
            if fits:live.add(fits)
    return live

def survey():
    hist=Counter()
    compare=0
    for m in range(5):
        for t in range(3):
            for tags in partitions(m):
                for rows in product(range(1<<t),repeat=m):
                    for h in (1,2) if t*m<=5 else (1,):
                        groups=possible(rows,tags,t,h)
                        menus={x for x in range(1<<m) if all(x&v for v in groups)}
                        reps=representatives(rows,tags)
                        predicted={x for x in range(1<<m) if all(x&r for r in reps)}
                        if menus!=predicted:raise ValueError((t,h,rows,tags))
                        cost=min(x.bit_count() for x in menus)
                        for x in menus:
                            isolated=all(not (x>>j&1) or (x&r)==1<<j for j,r in enumerate(reps))
                            if isolated!=(x.bit_count()==cost):raise ValueError('price')
                        hist[cost]+=1
                        compare+=1<<m
    print('PASS',sum(hist.values()),'tables with groups and hidden counts,',compare,'review copies')
    print('minimum size and frequency',sorted(hist.items()))
    for tags in [(0,0,0,0),(0,0,0,1),(0,1,2,3)]:
        rows=[1,2,3,1]
        groups=possible(rows,tags,2,1)
        good=[x for x in range(16) if all(x&v for v in groups)]
        size=min(x.bit_count() for x in good)
        print('visible 10 01 11 10 with groups',tags,'minimum',size,'minimal masks',[x for x in good if x.bit_count()==size])

if __name__=='__main__':survey()
