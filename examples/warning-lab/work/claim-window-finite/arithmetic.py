"""Finite cross-check of the examples using binomial coefficients and
partitioning start rows by their visible strips. Does not prove a tail bound.
"""
from collections import defaultdict
from math import comb

def need(cond,*case):
    if not cond:
        raise ValueError(case)

def count(n,k):
    return sum(comb(n,i) for i in range(k+1))

def width(u):
    return (u-1).bit_length()

def hit(n,k):
    s=count(n,k)
    return width(s+(n>k))>width(s)

def detail(k,hits,cap=10):
    last=hits[-1]
    need([n for n in range(4097) if hit(n,k)]==hits,"prefix",k)
    track=[]
    # Each possible remaining signal is represented by the offsets to all
    # remaining hits. Use the known last row and a full period of late rows.
    for b in range(cap+1):
        D=1 if b==0 else 2**(k.bit_length()-1+b)
        rows=last+1+D
        low=[count(n,k)%(1<<b) for n in range(rows+D+k)]
        groups=defaultdict(set)
        tags={}
        phase={}
        for i in range(rows):
            visible=tuple(low[i:i+k])
            need(visible==tuple(low[i+D:i+D+k]),"repeat",i,k,b)
            need(phase.setdefault(visible,i%D)==i%D,"phase",i,k,b)
            signal=tuple(n-i for n in hits if n>=i)
            groups[visible].add(signal)
            key=visible,i//D if i<=last else last//D+1
            need(tags.setdefault(key,signal)==signal,"decode",i,k,b)
        need(len(groups)==D,"count",k,b)
        cost=max(map(len,groups.values()))
        need(cost==last//D+2,"states",k,b)
        track.append(width(cost))
    print(f"PASS k={k} hits through 4096 {hits}, private widths for b=0..{cap} {track}")

def bills():
    cases=0
    for k in (3,4,7,14,16,17,18,42,257):
        for h in (1,8,123,4567):
            E=(h+2)*(16*k+2)+2
            K=(16*k+1)*E
            for C in (0,1,1000):
                u=29*C+3*(16*k+1)+K+2
                for t in (max(k+1,32),k+33,10**6):
                    d=(16*k+1)*t
                    L=K*t
                    s=d+1+L+(h+1)*(d+1)
                    need(2*L*(d+1)>(s+2)*k*(32*t),"room",k,h,t)
                    need(2*d<k*(32*t-1)+(2*t+k+1),"order",k,t)
                    for v in (32*t*u,32*(t+1)*u-1):
                        need(v//(32*u)==t,"scale",k,t)
                        need(d*(u+3)+(K+1)*t+v+1<29*t*(k*u-C)<=k*v-C,"bill",k,t)
                        cases+=1
    print("PASS paired exponent checks",cases)

if __name__=="__main__":
    for k,rows in [(2,[5,90]),(3,[7,23]),(14,[29])]:
        detail(k,rows)
    bills()
