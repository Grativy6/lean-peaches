"""Finite controls using exact binomial coefficients. The theorem inventory
is replayed separately. No dependencies beyond the Python standard library.
"""
from pathlib import Path
from math import comb
from collections import Counter

def need(x,note):
    if not x:raise ValueError(note)

def S(n,k):
    return sum(comb(n,j) for j in range(k+1))

def family():
    cases=0
    for k in range(1,36):
        for n in (0,1,17,42,137,512):
            for q in (1,2,3,4,7,32,53,256):
                a=[S(n+q*t,k) for t in range(k+1)]
                for j in range(k-1):a=[y-x for x,y in zip(a,a[1:])]
                need(2*a[0]==q**(k-1)*(2*(n+1)+(k-1)*(q-1)),(k,n,q))
                need(a[1]-a[0]==q**k,(k,n,q))
                cases+=1
    print("PASS last two differences in",cases,"cases")
    tested=0
    for k in range(2,33):
        p=k.bit_length()-1
        for d in range(7):
            q=1<<d
            for r in range(q):
                # A polynomial of degree k is divisible throughout the
                # progression iff all k+1 initial values are divisible.
                b=min((x&-x).bit_length()-1 for x in (S(r+q*t,k) for t in range(k+1)))
                if b:
                    if k%2==0:need(b+1<=(k-1)*d,(k,d,r))
                    else:need(b<=(k-1)*d+p+(k-3)//2,(k,d,r))
                tested+=1
    print("PASS ending tests",tested)

def slots():
    data=[list(map(int,s.split())) for s in Path(__file__).with_name("positions.txt").read_text().splitlines()]
    need(len(data)==360,"positions")
    result=Counter();prev=None;first=[];slots=[]
    for idx,(r,a,j,b,x,u,w) in enumerate(data):
        need(j==idx%20,"stage")
        if j==0:
            slots.append((r,a))
            need(r==x and b==r.bit_length() and r<16*(1<<a),(r,a))
        else:
            R,A,J,B,X,U,W=prev
            need((r,a)==(R,A) and j==J+1,"branch")
            q=1<<min(32,(1<<(J+1))+2+a)
            need(x%q==X%q,"nesting")
        if b<=32:
            need(x.bit_length()==b and u==x%131071 and w==x%127,idx)
            z=S(x,18)
            need(z%(1<<(2*a+(1<<(j+1))-2))==0,"floor")
            need(z%131071==S(u,18)%131071 and z%127==S(w,18)%127,"small readings")
        if b<=5 and x<=18:result["saturated"]+=1
        elif b==6 and x==37:result["halfway"]+=1
        elif (S(u,18)%131071).bit_count()!=1:result["first filter"]+=1
        else:
            first.append((r,a,j,b,x,u,w))
            need((S(w,18)%127).bit_count()!=1,"final")
            result["second filter"]+=1
        prev=data[idx]
    need(first==[(14,1,3,19,393230,17,38)],first)
    need(result=={"saturated":45,"halfway":4,"first filter":310,"second filter":1},result)
    need(len(slots)==len(set(slots))==18 and sum(2**a for _,a in slots)==168,"groups")
    print("PASS",dict(result))
    z=S(393230,18)
    need(2**282<z<2**283 and (z&-z)==2**16 and z%131071==1 and z%127==18,"counterfeit")
    print("PASS exact count at 393230",z)
    for b in range(13,19):
        # Enumerate zero positions by extending precisely one digit.
        # Count the smallest full groups by collapsing sibling positions.
        current=set(range(16))
        for i in range(1,b+1):
            current={c for r in current for c in (r,r+(1<<(i+3))) if S(c,18)%(1<<i)==0}
        need(len(current)==168,b)
        groups=0
        for j in range(b+3,-1,-1):
            h=1<<j
            paired={r for r in current if r<h and r+h in current}
            groups+=len(current)-2*len(paired)
            current=paired
        need(groups==18,(b,groups))
    print("PASS stable 18 groups, 168 positions at 13 through 18 bits")

if __name__=="__main__":
    family()
    slots()
