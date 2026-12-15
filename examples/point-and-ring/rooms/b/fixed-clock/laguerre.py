"""Rigorous large Laguerre diagonal by integer matrix blocks.
A pair (lo,hi) with a separate exponent e denotes [lo,hi] * 2**e.
All shifts round outwards. Standard Python only.
"""
from fractions import Fraction as Q
from math import factorial


def mul(a,b):
    left,x=a
    right,y=b
    if left>=0:
        if right>=0:return left*right,x*y
        if y<=0:return x*right,left*y
    if x<=0:
        if right>=0:return left*y,x*right
        if y<=0:return x*y,left*right
    p=left*right,left*y,x*right,x*y
    return min(p),max(p)


def add(a,b):
    return (a[0]+b[0],a[1]+b[1])


def compact(items,exponent,bits):
    shift=max(0,max(x.bit_length() for pair in items for x in pair)-bits)
    if shift==0:return items,exponent
    return [(l>>shift,-((-h)>>shift)) for l,h in items],exponent+shift


def matrix(lo,hi,x,bits):
    """Enclose the product T_hi ... T_lo for p_j = j! L_j(x)."""
    if hi-lo<=11:
        a,b,c,d=1,0,0,1
        for j in range(lo,hi+1):
            u,v=2*j-1-x,(j-1)**2
            a,b,c,d=u*a-v*c,u*b-v*d,a,b
        return compact([(i,i) for i in [a,b,c,d]],0,bits)
    mid=(lo+hi)//2
    (a,b,c,d),e=matrix(mid+1,hi,x,bits)
    (u,v,w,y),f=matrix(lo,mid,x,bits)
    values=[add(mul(a,u),mul(b,w)),add(mul(a,v),mul(b,y)),
            add(mul(c,u),mul(d,w)),add(mul(c,v),mul(d,y))]
    return compact(values,e+f,bits)


def exp_int(x,bits):
    """Taylor bracket on [0,1), then exactly bounded squaring."""
    steps=x.bit_length()
    t=Q(x,2**steps)
    total=term=Q(1)
    for i in range(1,65):
        term*=t/i
        total+=term
    # Each successive ratio from this point is less than 1/2.
    hi=total+term
    pair=((total*2**bits)//1,-((-hi*2**bits)//1))
    exponent=-bits
    for _ in range(steps):
        (pair,),exponent=compact([mul(pair,pair)],2*exponent,bits)
    return pair,exponent


def diagonal(n,bits=256):
    (p,_,prev,_),e=matrix(1,n,2*n,bits)
    assert p[0]*p[1]>0 and prev[0]*prev[1]>0
    v=mul(prev,(n,n))
    a,b=add(mul(p,p),mul(v,v))
    # Avoid a huge rational reduction by enclosing the positive factorial.
    y=factorial(n-1)
    (f,),i=compact([(y,y)],0,bits)
    exp,j=exp_int(2*n,bits)
    c,d=mul(mul(f,f),exp)
    scale=Q(2)**(2*e-2*i-j)
    assert c>0 and a>0
    return Q(a,d)*scale,Q(b,c)*scale


def bracket(lo,hi,precision=12):
    a,b=lo*10**precision//1,-((-hi*10**precision)//1)
    return f"[{a},{b}] / 10^{precision}"


if __name__=="__main__":
    for n in [4815,223120]:
        lo,hi=diagonal(n)
        assert hi-lo<Q(1,10**24)
        print("n",n,"at x=2n",bracket(lo,hi),"width below 1e-24")
        if n==223120:
            assert lo>Q("71021.35") and hi<Q("71021.36")
