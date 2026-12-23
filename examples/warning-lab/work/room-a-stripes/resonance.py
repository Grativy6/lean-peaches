"""Search aid, not used as a certificate. Track the regular value at a pole."""
from local import Census,valuation as v
from math import comb

def regular(a,bits):
    # 2^shift times the constant regular part at a.
    shift=max(1,(a+bits*2+10).bit_length())
    m=1<<(bits+shift)
    terms=[]
    for i in range(max(a+1,2*bits+2)):
        if i!=a and i-v(a-i)<bits:
            z=v(a-i)
            terms.append((i,((-2)**i * pow((a-i)>>z,-1,m) <<(shift-z))%m))
    lo=min(i+1-i.bit_length()-v(a-i) for i,_ in terms if i)
    def f(k):
        h=sum(w*comb(k,j) for j,w in terms if j<=k)%m
        return min(bits,v(h)-shift) if h else bits
    return lo,f

def lift(a,depth):
    lo,f=regular(a,depth+6)
    group=[0]
    for e in range(1,depth+1):
        group=[z for k in group for z in [k,k+(1<<(e-1))] if f(z)>=e+lo]
        if not group:break
    return group

def split(k,a,d,bits=128):
    c=Census(k,bits)
    L=c.degree
    u=L(a,d)
    even=L(a,d+1)
    odd=L(a+(1<<d),d+1)
    return u[0]-even[0]-odd[0], (a,d,u[1:],even[1:],odd[1:])

def early(k,d=16):
    out=[]
    for a,b in [(10,7),(18,12)]:
        for level in range(b,d+1):
            for center in range(a,1<<level,1<<b):
                n,row=split(k,center,level)
                if n:out.append(row)
    return out
