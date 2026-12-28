"""Can two histograms of individual appearances replace the full stack?"""
from collections import Counter
from math import prod
from recover import cards,parts

def read_stack(shape):
    n=sum(shape)
    v=list(cards(shape,n//2))
    smallest=min(map(int.bit_count,v))
    first=[w for w in v if w.bit_count()==smallest]
    second=[w for w in v if w.bit_count()==smallest+1]
    hits=lambda bin:[sum((w>>i)&1 for w in bin) for i in range(n)]
    a,b=hits(first),hits(second)
    M=len(first)
    return M,Counter(x for x in a if 0<x<M),Counter(y for x,y in zip(a,b) if x==0),len(v)

def even_profile(d,M):
    assert M%(d+1)==0
    return Counter(i*(M//(d+1)) for i in range(1,d+1) for _ in [0,1])

def odd_profile(d,M):
    return Counter((i+1)*(d+1-i)*M for i in range(d+1))

def predicted(v):
    M=prod(x//2+1 for x in v if x%2==0)
    a,b=Counter(),Counter()
    for t in v:
        if t%2==0:a+=even_profile(t//2,M)
        else:b+=odd_profile(t//2,M)
    return M,a,b

def unpack(a,b):
    M=2*sum(x*v for x,v in a.items())//sum(a.values()) if a else 1
    assert M>0 and (not a or M*sum(a.values())==2*sum(x*v for x,v in a.items()))
    a,b=a.copy(),b.copy()
    v=[]
    while a:
        low=min(a)
        assert low>0 and M%low==0
        d=M//low-1
        assert d>0 and a[low]%2==0
        take=even_profile(d,M)
        assert take<=a
        a-=take
        v.append(2*d)
    while b:
        low=min(b)
        assert low>0 and low%M==0
        d=low//M-1
        assert d>0 and b[low]%2==0
        take=odd_profile(d,M)
        assert take<=b
        b-=take
        v.append(2*d+1)
    assert prod(t//2+1 for t in v if not t%2)==M
    return tuple(sorted(v))

count=direct=observed=0
for n in range(9,44,2):
    for v in parts(n):
        if sum(t%2 for t in v)<3:continue
        M,a,b=predicted(v)
        assert unpack(a,b)==v
        count+=1
        if n<=23:
            F,G,H,number=read_stack(v)
            assert (F,G,H)==(M,a,b)
            direct+=1;observed+=number
        if v in ((3,9,9),(5,5,11),(2,2,3,3,3),(3,3,3,4),(2,3,5,5,6)):
            print(v,'M',M,'fractional',dict(sorted(a.items())),'never used at minimum',dict(sorted(b.items())))
print('PASS no M supplied. Direct families',direct,'legal cards',observed,'profiles through 43 drawers',count)
