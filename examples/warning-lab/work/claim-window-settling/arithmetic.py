"""Independent finite checks. Uses the whole integer polynomial,
with no dependency on the Lean slope classifier or its certificates.
"""
from collections import Counter
from math import comb, factorial, gcd, prod
from pathlib import Path

root = Path(__file__).resolve().parent

def require(ok,info):
    if not ok:raise ArithmeticError(info)

def form(k):
    a=[1]
    w=[1]
    for i in range(k):
        w=[u-i*v for u,v in zip([0]+w,w+[0])]
        a=[(i+1)*u+v for u,v in zip(a+[0],w)]
    return a

def count(k,y,b):
    n=k.bit_length()-1+b
    fac=factorial(k)
    M=(fac&-fac)<<b
    a=form(k)
    a[0]-=fac*y
    stack=[(a,n)]
    total=0
    while stack:
        a,n=stack.pop()
        a=[x%M for x in a]
        while a and not a[-1]:a.pop()
        if not a:
            total+=1<<n
            continue
        if not n:
            total+=int(not a[0])
            continue
        if a[0]%gcd(M,*a[1:]):continue
        stack.append(([v<<i for i,v in enumerate(a)],n-1))
        # Horner translation by 1, followed by scaling the variable by 2.
        for t in range(len(a)-1,0,-1):
            for i in range(t-1,len(a)-1):a[i]+=a[i+1]
        stack.append(([v<<i for i,v in enumerate(a)],n-1))
    return total

def S(n,k):return sum(comb(n,j) for j in range(k+1))

def stream(b):
    # Direct lift by testing the two extensions of each root.
    r=1
    for i in range(b):
        good=[x for x in [r,r+(1<<(i+2))] if (3*x*x+5)%(1<<(i+4))==0]
        require(len(good)==1,(i,r))
        r=good[0]
    return S(r,3)%(1<<b)

def check():
    samples=Counter()
    prev=prev2=0
    positions=0
    for line in (root/'fast.txt').read_text().splitlines():
        kind,*rest=line.split()
        samples[kind]+=1
        if kind=='stream':
            b,x,z,c,d,q=map(int,rest)
            require(x==stream(b) and z==(2-x)%(1<<b),b)
            require(x%(1<<(b-1))==prev and z%(1<<(b-1))==prev2,b)
            prev,prev2=x,z
            require(c==d==1+(1<<((b+1)//2)),(x,z,b))
            for y,target in [(x,c),(z,d),(378,q)]:
                require(count(3,y,b)==target,(y,b,target))
                if b<=12:
                    require(sum(S(i,3)%(1<<b)==y%(1<<b) for i in range(2<<b))==target,(b,y))
                    positions+=2<<b
        else:
            x,b,c=map(int,rest)
            k,y=(x,0) if kind=='zero' else (3,x)
            for w in (b,b+1,b+3):
                require(count(k,y,w)==c,(k,y,w))
            require(count(k,y+(1<<b),b+3)==c,(k,y,b+3))
    require(samples=={'stream':40,'zero':64,'integer':9},samples)
    print('PASS',dict(samples),'readings, direct checks on',positions,'input positions')
    for k in range(1,19):
        m=k.bit_length()-1
        for b in range(1,8):
            q=1<<(m+b)
            freq=Counter(S(i,k)%(1<<b) for i in range(q))
            threshold=(1<<((b+1)//2))+(1<<format(k,'b').count('0'))
            ext=Counter(S(i,k)%(2<<b) for i in range(2*q))
            for y in range(1<<b):
                if freq[y]<threshold:
                    require(ext[y]==freq[y]==ext[y+(1<<b)],(k,b,y))
    print('PASS threshold implication on',18*((1<<8)-2),'reading cells')
    require(S(37,18)==1<<36,'halfway')
    require((S(1<<1024,18)-1).bit_length()==18380,'next band')
    print('PASS eighteen-swap halfway and next band width')

if __name__=='__main__':check()
