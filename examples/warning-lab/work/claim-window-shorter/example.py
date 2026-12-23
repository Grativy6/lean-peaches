"""Recreate the chosen 24-swap example and locate the first two differing bits."""
from math import comb,prod

def need(ok):
    if not ok:raise ValueError("worked example changed")

def count(n):
    return sum(comb(n,j) for j in range(25))

def make(low):
    exponent=17*19*13
    target=1<<exponent
    m=prod((1<<i)-1 for i in (17,19,13))
    # The zero branch at k=24 consumes the first four input bits.
    seed=0
    for j in range(low):
        if (count(seed)>>j)&1:seed+=1<<(4+j)
        need(count(seed)%(1<<(j+1))==0)
    width=1<<(4+low)
    first=(seed*pow(m,-1,width)%width)*m
    step=width*m
    # Find the first row whose count exceeds the target.
    lo,hi=0,1
    while count(hi)<=target:hi*=2
    while lo+1<hi:
        mid=(lo+hi)//2
        if count(mid)>target:hi=mid
        else:lo=mid
    need(count(hi-1)<=target<count(hi))
    n=hi+(first-hi)%step
    a=count(n)
    need(n%width==seed and n%m==0)
    need(a.bit_length()==target.bit_length() and a>target)
    need((a-target)%((1<<low)*m)==0)
    need(all(a%((1<<j)-1)==1 for j in [17,19,13]))
    return n,a.bit_length(),a.bit_length()-(a^target).bit_length(),(a&-a).bit_length()-1

if __name__=='__main__':
    result=make(42)
    need(result==(456109440139776983982819608372378274937271173518458896,4200,84,42))
    print("PASS row, length, matching digits from left and right",result)
