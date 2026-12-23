"""Independent product expansion and rational square fit. Python standard library only."""
from fractions import Fraction as Q
from math import factorial,comb

def prod(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def eval_at(p,x):
    v=0
    for a in p:v=v*x+a
    return v

def need(ok):
    if not ok:raise ValueError("coefficient control failed")

def row(m):
    k=2*m
    scale=4**m
    p=[0]*(k+1)
    falling=[1]
    for i in range(k+1):
        factor=2**(k-i)*(factorial(k)//factorial(i))
        for j,v in enumerate(falling):p[k-i+j]+=v*factor
        falling=prod(falling,[1,k-3-2*i])
    h=[Q(1)]
    for j in range(1,m+1):
        h.append((Q(p[j])-sum(h[t]*h[j-t] for t in range(1,j)))/2)
    need(all((a*scale).denominator==1 for a in h))
    hh=[int(scale*v) for v in h]
    r=[u*scale**2-v for u,v in zip(p,prod(hh,hh))]
    first=next(i for i,t in enumerate(r) if t)
    need(first>m)
    budget=lambda d:2*sum(map(abs,hh))+(2+2**d)*sum(map(abs,r))+k
    for n in [0,1,2,k,2*k+1,90,2**(budget(64).bit_length())]:
        x=2*n-k+3
        actual=(2**k)*factorial(k)*sum(comb(n,i) for i in range(k+1))
        need(eval_at(p,x)==actual)
        need(eval_at(hh,x)**2+eval_at(r,x)==scale**2*actual)
    for d in [0,1,32,64,137]:
        x=2*budget(d)-k+3
        need(eval_at(r,x)*r[first]>0 and abs(eval_at(r,x))*2**d<=eval_at(hh,x))
    if k==18:need(r[first]<0 and budget(64)<=2**200)
    if k==20:need(r[first]<0 and 2**200<budget(64)<=2**216)
    if k==2:need(r[first]>0 and budget(0)==346)
    return k,first,r[first],budget(0).bit_length(),(budget(64)-1).bit_length()

if __name__=="__main__":
    print("k  first-index  first-coefficient  overhead  least-U-for-64")
    for m in range(1,21):print(*row(m))
    print("PASS 20 rational fits, 140 count comparisons and 100 scale checks")
