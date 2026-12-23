"""Exact low digits for the sixteen-swap column. Python is only a source of witnesses."""
from pathlib import Path
import math,json,re,sys
P=[20922789888000,13869128448000,7149130156800,-1894529909376,2747845864464,-1361614072000,533435706440,-146807212552,30421321073,-4732499200,558606620,-49653968,3283462,-156800,5140,-104,1]
der=[i*x for i,x in enumerate(P) if i]
assert math.factorial(16)==P[0]==638512875*2**15
def ev(poly,x):
    r=0
    for c in reversed(poly):r=r*x+c
    return r
def total(n,k=16):
    # Independent exact division, also valid for n < k.
    a=out=1
    for j in range(1,k+1):
        a,r=divmod(a*(n+1-j),j)
        assert not r
        out+=a
    return out
def roots(bits):
    """Representatives mod 2^(bits+4), ordered by the four input bits."""
    assert bits>=0
    values=[]
    for r in range(16):
        x=r
        for i in range(min(bits,12)):
            if total(x)>>i&1:x+=16<<i
        current=min(bits+4,16)
        while current<bits+4:
            current=min(2*current-11,bits+4)
            modulus=1<<current
            a,t=divmod(ev(P,x),2048)
            b,u=divmod(ev(der,x),2048)
            assert not t and not u and b%2
            x=(x-a*pow(b,-1,modulus))%modulus
        assert x%16==r and 0<=x<1<<(bits+4)
        assert total(x)%(1<<bits)==0 and ev(P,x)==math.factorial(16)*total(x)
        values.append(x)
    return values
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python with assertions enabled')
    sys.set_int_max_str_digits(0)
    print('allowance 16')
    for t in (33,440,6800,8192,8193):
        r=roots(t)
        print(t, r.index(min(r)), min(r).bit_length()-1,total(min(r)).bit_length()-1)
    print('low residues', [(x%16,x)for x in roots(33)])
