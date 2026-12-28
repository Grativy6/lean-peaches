"""Follow-up experiment. Count edits of slips, keeping envelope identity."""
from collections import Counter
from math import gcd
from check import catalog,observed
from verify import require

def dist(u,v):
    c,d=Counter(u),Counter(v)
    return max((c-d).total(),(d-c).total())

def fee(p,q):
    return sum(dist(u,v) for u,v in zip(p,q))

def common(packet):
    row=tuple((side,x) for side,values in enumerate(packet) for x in values)
    yield row
    for i,x in enumerate(row):
        if i and row[i-1]==x:continue
        yield row[:i]+row[i+1:]
        for j in range(i+1,len(row)):
            if j>i+1 and row[j-1]==row[j]:continue
            yield row[:i]+row[i+1:j]+row[j+1:]

def run():
    seen={};aliases={};cases=profiles=bags=close=0;first=None;which=Counter()
    for t in catalog(43):
        m,p=observed(t);u,v=p
        found=aliases.setdefault(v,(m,tuple(x for x in t if x%2)))
        require(found==(m,tuple(x for x in t if x%2)),(found,t))
        g=gcd(*v)
        require(g in (m,2*m),'gcd')
        a=max(x//2+1 for x in t if x%2)
        h=max(v)
        require(h==m*((a+1)**2//4),(t,h))
        if g==2*m:
            d=a//2
            require(h//g==d*(d+1)//2,(a,d,h))
            if d>=3:require(v.count(h)==v.count(h-g)>0,t)
            which['doubled']+=1
        else:
            if a%2:require(2*v.count(h)==v.count(h-g),t)
            elif a>=4:require(v.count(h-g)==0,t)
            which['direct']+=1
        profiles+=1
        if sum(t)>31:continue
        cases+=1
        for q in common(p):
            prior=seen.setdefault(q,[])
            require(not prior or prior[-1][0]!=t,'repeated erasure')
            for old,z in prior:
                close+=1
                price=fee(p,z)
                if first is None:first=(old,t,price)
                require(price>=3,(t,old,price))
            prior.append((t,p))
            bags+=1
    price=fee(observed((3,3,3))[1],observed((3,3,5))[1])
    require(price==3,'three edits')
    print('Through 31 drawers',cases,'profiles,',bags,'distinct erasures within profiles,',len(seen),'keys')
    print('Pairs sharing a subbag after up to two drops on each side',close,'first',first)
    print('PASS minimum fixed-envelope distance',price,'between (3,3,3) and (3,3,5)')
    print('Through 43 drawers',profiles,'profiles,',len(aliases),'second envelopes')
    print('PASS second envelope fixes M and odd factors on this inventory.',dict(which))

if __name__=='__main__': run()
