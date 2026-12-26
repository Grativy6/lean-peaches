"""Compare two disclosure rules on the same visible inputs. No source prices."""
from itertools import combinations,product
from collections import Counter

def smallest(m,columns):
    if not m:return 0
    for k in range(1,len(columns)+1):
        for view in combinations(columns,k):
            mask=0
            for v in view:mask|=v
            if mask==(1<<m)-1:return k
    return None

def examples():
    for m,t,h in product(range(1,5),range(4),range(1,5)):
        if t+h<=5 and m*(t+h)<=16:yield m,t,h

def run():
    count=sheets=blocks=fail=0
    signatures=Counter()
    for m,t,h in examples():
        allmask=(1<<m)-1
        stable=[True]*2**(m*h)
        for visible in product(range(allmask+1),repeat=t):
            sheets+=1
            pending=sum(1 for i in range(m) if all(not v>>i&1 for v in visible))
            core=smallest(m-pending,[]) if pending==m else next(
                n for n in range(t+1) if any(sum(1 for i in range(m)
                    if any(v>>i&1 for v in view))==m-pending for view in combinations(visible,n)))
            tied=set()
            free=set()
            public=smallest(m,visible)
            for j,extra in enumerate(product(range(allmask+1),repeat=h)):
                count+=1
                result=smallest(m,visible+extra)
                free.add(result)
                if all(v in (0,allmask) for v in extra):tied.add(result)
                if result not in {1,public}:stable[j]=False
            if tied!={1,public}:raise ValueError('shared sheet')
            expected=set(range(1,1+core+min(h,pending)))
            if pending:expected.add(None)
            if free!=expected:raise ValueError('free range')
            equal=core+min(h,pending)<=1 or (pending==0 and core==2)
            if equal!=(tied==free):raise ValueError('scope equivalence')
            signatures['same' if equal else 'narrower']+=1
        if t:
            for k,b in enumerate(product(range(allmask+1),repeat=h)):
                blocks+=1
                compatible=allmask in b or all(v==0 for v in b)
                if compatible!=stable[k]:raise ValueError((t,h,m,b,stable[k]))
                if not compatible:
                    fail+=1
                    item=next(v for v in b if v)
                    witness=(allmask^item,)*t
                    if smallest(m,witness) is not None or smallest(m,witness+b)!=2:
                        raise ValueError('counterexample')
    print(sheets,'visible sheets with hidden counts,',count,'fillings,',dict(signatures))
    print(blocks,'fixed hidden blocks with visible budget,',fail,'rejected by some visible sheet')
    for m in [2,3,4]:
        fixed=tuple(1<<i for i in range(m))
        hits=Counter(smallest(m,fixed+(x,)) for x in range(1<<m))
        print(m,'quotes. Free counts',dict(hits),'common costs',sorted({1,smallest(m,fixed)}))
if __name__=='__main__':run()
