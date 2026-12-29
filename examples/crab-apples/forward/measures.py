"""Finite tests with exact arithmetic. See measures.json for the questions."""
from itertools import product,combinations,permutations
from fractions import Fraction as F
from collections import defaultdict
from math import ceil,prod,gcd
from functools import lru_cache

P=[2,3,5,7,11,13,17,19,23,29,31]
def cases(i):
    if i==42:return list(product(range(1,61),repeat=2))
    if i==51:return [(x,)for x in range(-1000,1001)]
    if i==65:return list(product(range(9),range(21)))
    if i==66:return list(product(range(2,9),range(1,5)))
    if i==74:return [(x,)for x in range(155)]
    if i==75:return list(product([3,5,7,11,13,17,19,23],range(2),range(8)))
    raise ValueError(i)

def factor(n):
    powers=[]
    for p in range(2,61):
        if any(p%a==0 for a in range(2,p)):continue
        k=0
        while n%p==0:n//=p;k+=1
        powers.append(k)
    return powers

def cuts(j):
    fee=F(232635,100000)**2*F(1380649,10**17)*300
    def cost(x,y):
        t=F(x+y+2*j,2*10**9)
        assert F(x,10**9)<t<F(y,10**9)
        return max(ceil(10**9*fee/(F(z,10**9)-t)**2)for z in (x,y))
    a,b=cost(417434189,417813310),cost(1023684235,1027364034)
    return [a,b,a+b,max(0,a+b-625347518)]

def subsets(n,k):
    primes=P[:n];p0=prod(primes)
    vals=[p0**k*(p0//p)for p in primes]
    def test(m,t):
        return frozenset.intersection(*[frozenset([x%m])for x in t])
    answers=[]
    for depth in (k,k+1):
        mod=[p**j for p in P for j in range(1,depth+1)]
        ref=[test(m,vals)for m in mod]
        good=[]
        for q in range(1,1<<n):
            t=[x for j,x in enumerate(vals)if q>>j&1]
            if all(test(m,t)==r for m,r in zip(mod,ref)):good.append(q)
        answers.extend([len(good),*good])
    return answers

@lru_cache(None)
def frame(d):
    original=[];aligned=[]
    for p in [7,11]:
        t=[sum((y*y-x**3+d*d*x)%p==0 for y in range(p))for x in range(p)]
        original.extend(t);aligned.extend(t[d*j%p]for j in range(p))
    return tuple(original),tuple(aligned)

def det(a):
    k=len(a);total=0
    for p in permutations(range(k)):
        inv=sum(p[i]>p[j]for i,j in combinations(range(k),2))
        total+=(-1)**inv*prod(a[j][p[j]]for j in range(k))
    return total

def pivots(p,s,m):
    idx=[i for i in range(3)if m>>i&1]
    result=[]
    for sign in (1,-1):
        table=[]
        for j in idx:
            slope=p**(1-s)*(1+p*(j+1)if j<2 else sign)
            table.append([z*(p*j)**k for z in (1,slope) for k in range(len(idx))])
        old=1;total=0
        for count,i in enumerate(idx,1):
            minors=[det([[row[t]for t in cols] for row in table[:count]])for cols in combinations(range(2*len(idx)),count)]
            current=gcd(*minors)
            assert current>0 and current%old==0
            factor=current//old;old=current
            while factor%p==0:factor//=p;total+=p**(2-i)
        result.append(total)
    return result

def solve(i,c):
    if i==42:
        a,b=c;common=1;used=0;stay=0
        for j,(x,y)in enumerate(zip(factor(a),factor(b))):
            if x or y:used|=1<<j
            if x!=y:stay|=1<<j
        common=gcd(a,b)
        return [a//common,b//common,used,stay,used^stay]
    if i==51:return cuts(c[0])
    if i==65:
        n,r=c
        a,b=[{int(F(v,10**(8-n))+F(1,2))for v in range(x-r,x+r+1)}for x in (2630476743,2630476744)]
        return [min(a),max(a),min(b),max(b),len(a&b)]
    if i==66:return subsets(*c)
    if i==74:
        d=defaultdict(set)
        for x in range(1,c[0]+1):
            if gcd(x,77)>1:continue
            u,v=frame(x);d[u].add(v)
        size=max(map(len,d.values()),default=0)
        return [size,max(0,size-1).bit_length(),len(d)]
    if i==75:return pivots(*c)
    raise ValueError(i)

def inspect(i,rows):
    d=dict(rows)
    if i==42:
        assert d[30,5][:2]==d[6,1][:2]and d[30,5][-1]==4 and d[25,5][-1]==0
        return f"{sum(bool(z[-1]) for z in d.values())} pairs lose at least one label. A 5 disappears in 30/5 but stays visible in 25/5."
    if i==51:
        a,b,fee,extra=d[0,]
        assert a<625347518<fee and extra==fee-625347518
        assert all(z==d[-j,]and z[2]>fee for (j,),z in rows if j)
        return f"The rounded midpoint plan costs {fee:,} nano-pJ. It exceeds the sample battery by {extra:,}. Every nonzero tested displacement costs more."
    if i==65:
        assert d[7,0][-1]==1 and d[8,0][-1]==0 and d[8,1][-1]==2
        return "Eight decimals distinguish the nominal pair. With one final-place unit of uncertainty, two different eight-place readings are compatible with both."
    if i==66:
        for (n,k),z in rows:
            assert z[0]==(1<<n)-1-n and z[-2:]==[1,(1<<n)-1]
        return "With eight entries, 247 different subsets work through the stated depth. At the next power only the full roster survives."
    if i==74:
        assert all(z[1]==int(n>=9)+int(n>=39) for (n,),z in rows)
        u=[frame(n) for n in (17,38,39)]
        assert len(set(x for x,y in u))==1 and len(set(y for x,y in u))==3
        return "The bit price rises at bounds 9 and 39. At 39 the three sources 17, 38 and 39 share the same observation and require three different answers."
    if i==75:
        assert d[17,0,7]==[19,18]and all(d[17,0,k][0]==d[17,0,k][1] for k in range(7))
        assert d[17,1,5]==[1,0]
        return "The seven proper subpanels agree for the original 17-example. The full panel gives 19 and 18. At the other scale even a pair can expose the sign."
    raise ValueError(i)
