"""Exact update price and maximizing backup masks for three contributors.
Mask positions 1 to n-1 refer to adjacent pairs, with one supplier per turn.
The returned layout records the minimal stretches with multiple supporters.
"""
from math import comb
import argparse


def layouts(n):
    if not isinstance(n,int) or isinstance(n,bool) or n < 1:
        raise ValueError("use a positive integer number of links")
    full="1"*(n-1)
    if n<=6:
        return (full,)
    p,q=(2,2) if n%2==0 else (2,3) if n<=13 else (1,2)
    k=(n-2-p-q)//2
    b="1"*p+"0"+"10"*k+"1"*q
    assert len(b)==n-1
    if n==7:
        return full,b,b[::-1]
    return (b,) if b==b[::-1] else (b,b[::-1])


def score(mask):
    """Integer recursion on the number of legal paths. Working space O(n)."""
    if set(mask)-{"0","1"}:
        raise ValueError("expected a binary mask")
    weights=[1]
    z=0
    for j,bit in enumerate(mask,1):
        old=z
        if bit=="1":
            z=j
        total=0
        new=[]
        for i in range(z+1):
            if i<=old:
                total+=weights[i]
            if i==z and z>old:
                new.append(0)
            elif old<=i<z:
                new.append(2*total)
            else:
                new.append(total)
        weights=new
    return sum(weights)


def quote(n,gone=0):
    """Prior one-departure answers are shared. gone names are also shared."""
    masks=layouts(n)
    if gone==2:
        value=comb(2*n,n)//(n+1)
    elif gone in (0,1):
        value=score(masks[0])
    else:
        raise ValueError("gone must be 0, 1 or 2")
    return value,(value-1).bit_length()


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("links",type=int)
    p.add_argument("--gone",type=int,choices=(0,1,2),default=0)
    args=p.parse_args()
    count,bits=quote(args.links,args.gone)
    if args.gone<2:
        for s in layouts(args.links):
            print("pair pattern",s or "(no pairs)")
    print("possible updates",count)
    print("fixed-width extra bits",bits)
