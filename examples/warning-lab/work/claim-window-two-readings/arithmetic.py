"""Check bounded controls independently with exact integers.
The odd search starts at 2k+2 and ends at the coarse 3/8 ceiling.
It uses k! S modulo a power of two and a fixed cap on the output bits.
The compiled Lean search uses the sharper LCM bound and moving threshold.
"""
from math import comb,factorial,gcd,lcm
from pathlib import Path
from ast import literal_eval

residues=[93460,20194,40199,97328,1954,77354,20194,126761,72619,113874,71796,86132,55211,100674,3097,67839]

def need(test, info):
    if not test:raise ValueError(info)

def S(n,k):
    return sum(comb(n,j) for j in range(k+1))

def odd_sweep(k):
    m=k.bit_length()-1
    hi=(3<<(2*k-3))
    A=2*k+2
    v=(factorial(k)&-factorial(k)).bit_length()-1
    stack=[(A+i,m) for i in range(1<<m)]
    exact=[];visits=0
    while stack:
        r,d=stack.pop()
        if r>=hi:continue
        visits+=1
        q=1<<d
        if r+q>=hi:
            if S(r,k).bit_count()==1:exact.append(r)
            continue
        bits=min(2*(d-m)+2,2*k+1)
        M=1<<(bits+v)
        mask=M-1
        def value(n):
            c=z=1
            for j in range(1,k+1):
                c=c*(n+1-j)&mask
                z=(z*j+c)&mask
            return z
        s=value(r)
        slope=value(r+q)-s
        g=gcd(slope,M)
        if s%g:continue
        if g==M:
            stack.extend([(r,d+1),(r+q,d+1)])
        else:
            step=M//g
            j=(-s//g)*pow(slope//g,-1,step)%step
            stack.append((r+q*j,d+step.bit_length()-1))
    return sorted(exact),visits

def second_differences():
    samples=0
    for k in range(2,65):
        m=k.bit_length()-1
        for a in range(7):
            q=1<<(m+a)
            mod=1<<(2*a+2)
            for start in [0,17,42,137]:
                fails=False
                for r in range(start,start+k-(1<<m)+1):
                    x,y,z=[S(r+j*q,k) for j in range(3)]
                    e=x-2*y+z
                    need(e%mod==0,(k,a,r))
                    fails|=bool(e%(2*mod))
                    for j in [5,17]:
                        need((S(r+q*j,k)-x-j*(y-x))%mod==0,(k,r,a,j))
                    samples+=1
                need(fails,"one more bit")
    print("PASS",samples,"two-reading samples including every sharpness interval tested")

def final_case():
    p=2**17-1
    need(pow(2,1048578,p)==2,"stride")
    keep=[]
    for i,r in enumerate(residues):
        for h in range(586):
            z=S((r+2*h)%p,16)%p
            if z.bit_count()==1:keep.append((i,h,z))
    need(keep==[(13,585,2048)],keep)
    need(S(111,16)%127==17 and all(2**b%127!=17 for b in range(7)), "third reading")
    print("PASS 9376 cases for the second reading, sole survivor",keep,"then 17 modulo 127")

def search():
    rows=(Path(__file__).resolve().parent/"exploration.txt").read_text().splitlines()
    need(len(rows)==128,len(rows))
    later=[];cost=0
    for i,line in enumerate(rows):
        raw,cut,L=line.split(maxsplit=2)
        k=2*i+3
        need(k==int(raw),raw)
        need(int(cut)==lcm(*range(1,k+1))*(4 if k&(k+1)==0 else 1),cut)
        found,visits=odd_sweep(k)
        cost+=visits
        need(found==sorted(literal_eval(L)),(k,found,L))
        later += [(k,n) for n in found]
    need(later==[(3,23)],later)
    print("PASS independent odd scan, 128 limits 3..257,",cost,"visited classes, later",later)

if __name__=="__main__":
    second_differences()
    final_case()
    search()
