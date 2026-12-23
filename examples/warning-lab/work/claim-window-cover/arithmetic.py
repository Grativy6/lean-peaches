"""Independent check using exact binomial coefficients and high-to-low expansion.

For each k take one full period at 10 bits. Shorter periods are its prefixes.
Descend through siblings from the empty ending and stop whenever a block is
constant. No imports from Lean or the browser.
"""
from math import comb
from collections import Counter, defaultdict

def need(ok, note):
    if not ok:
        raise ValueError(note)

def count(n, k):
    return sum(comb(n, j) for j in range(k+1))

def partition(samples):
    stacks = [(0, 0, samples)]
    classes = defaultdict(list)
    while stacks:
        d, r, s = stacks.pop()
        if s.count(s[0]) == len(s):
            classes[s[0]].append((d, r))
        else:
            stacks.append((d+1,r+(1<<d),s[1::2]))
            stacks.append((d+1,r,s[0::2]))
    return classes

def check():
    periods=readings=endings=positions=0
    for k in range(1,33):
        m=k.bit_length()-1
        exact=[count(n,k) for n in range(1<<(m+10))]
        full=1<<format(k,"b").count("0")
        for b in range(1,11):
            D=m+b
            samples=[x%(1<<b) for x in exact[:1<<D]]
            known=Counter(samples)
            classes=partition(samples)
            periods+=1
            need(len(classes)==1<<b,(k,b))
            for y,group in classes.items():
                loc=(k,b,y)
                n=sum(1<<(D-d) for d,r in group)
                need(n==known[y],loc)
                need(len(group)<=k and sum(d==D for d,r in group)==full,loc)
                need(y%2==0 or n==full,loc)
                need(k!=(1<<m) or n==k,loc)
                readings+=1
                endings+=len(group)
                positions+=n
                if loc==(7,9,0):
                    need(sorted(group)==[(4,15),(6,23),(10,134),(10,410),(10,453),(11,836)],loc)
                    need(n==167 and (n-1).bit_length()==8 and (len(group)-1).bit_length()==3,loc)
                    need(len({tuple(samples[(r+i)%len(samples)] for i in range(k))
                              for r,v in enumerate(samples) if not v})==167,loc)
                    print("Seven swaps, nine zeroes",sorted(group),"futures",n)
    for n,q,next_value in [(15,32,221),(23,763,91),(31,6977,57)]:
        need(count(n,7)==512*q and count(n+1,7)%512==next_value,n)
    need((periods,readings,endings)==(320,65472,443970),"coverage")
    print("PASS",periods,"periods",readings,"readings",endings,"endings",positions,"positions")

if __name__=="__main__":
    check()
