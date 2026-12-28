"""Two independent counts for the minimum layouts in The Chain Theorem."""
from math import factorial,prod
from collections import Counter
from recover import parts

def compute(kmax):
    total=2*kmax+1
    # Ordinary partition numbers. Zero objects admit one empty partition.
    part=[1]+[0]*total
    for v in range(1,total+1):
        for w in range(v,total+1):
            part[w]+=part[w-v]
    unordered=[[0]*4 for _ in range(total+1)]
    unordered[0][0]=1
    # Ascending sizes make each multiset enter once. The last state means >=3 odd.
    for v in range(2,total+1):
        for w in range(v,total+1):
            for q,a in enumerate(unordered[w-v]):
                unordered[w][min(3,q+(v%2))]+=a
    ordered=[[0]*4 for _ in range(total+1)]
    ordered[0][0]=1
    # Choose the final block after the rest. Every order is distinct.
    for w in range(2,total+1):
        for v in range(2,w+1):
            for q,a in enumerate(ordered[w-v]):
                ordered[w][min(3,q+(v%2))]+=a
    fib=[0,1]
    for i in range(2,total+1):fib.append(fib[-1]+fib[-2])
    return part,unordered,ordered,fib

def run():
    p,U,O,F=compute(150)
    print('k drawers ordered families')
    for k in range(2,151):
        n=2*k+1
        a=p[n]-p[n-1]-sum(p[:k])
        b=F[2*k]-(k+1)*2**(k-2)
        assert U[n][3]==a and O[n][3]==b
        if k<=16:
            wins=[v for v in parts(n) if sum(d%2 for d in v)>=3]
            assert a==len(wins)
            assert b==sum(factorial(len(t))//prod(factorial(q) for q in Counter(t).values()) for t in wins)
        if k<=16 or k in (17,23,42,100,150):print(k,n,b,a)
    print('PASS formula vs parity DP for k=2 through 150. Block enumeration and multinomial check through 16.')
if __name__=='__main__':run()
