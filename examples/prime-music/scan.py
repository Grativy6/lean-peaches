"""Search the closed interval [1, limit]. No six-divisibility filters.
A triple with r low hits in one bar contains exactly 3r consecutive primes.
A triple with at least six hits per bar must match the first five gaps of
each copy. Use those gaps only as a shortlist, then check every position.
"""
from bisect import bisect_left
from collections import defaultdict
from math import isqrt
import argparse
import json


def sieve(n):
    mark = bytearray([1]) * (n+1)
    mark[:2] = b"\x00\x00"
    for i in range(2, isqrt(n)+1):
        if mark[i]:
            mark[i*i::i] = bytes((n-i*i)//i+1)
    return mark


def search(n, first, min_hits=6):
    """The caller can supply another set of low hits for a control test."""
    p = [i for i, hit in enumerate(first) if hit]
    m = len(p)
    # Item j in p has one-based rank j+1.
    ranks = sieve(m)
    accepted = []
    def verify(i, r):
        if i+3*r > m:
            return
        w = p[i+r]-p[i]
        if p[i+2*r]-p[i+r] != w:
            return
        # The entire second and third sets of low notes must be translations.
        for j in range(i+1, i+2*r):
            if p[j+r] != p[j]+w:
                return
        b = ranks[i+1:i+1+r]
        if 1 not in b or b != ranks[i+1+r:i+1+2*r] or b != ranks[i+1+2*r:i+1+3*r]:
            return
        # Include the last hit and exclude both neighboring hits. This also
        # handles a bar that begins in the middle of a run of rests.
        prev = p[i-1] if i else 0
        following = p[i+3*r] if i+3*r < m else n+1
        lo = max(prev+1,p[i+3*r-1]-3*w+1)
        hi = min(p[i],following-3*w)
        for s in range(lo,hi+1):
            if s < p[i] and not (ranks[i] == ranks[i+r] == ranks[i+2*r]):
                continue
            accepted.append((s,w,r))

    for r in range(1,min_hits):
        for i in range(m-3*r+1):
            verify(i,r)

    # Equal bars have equal low offsets. For r >= min_hits they therefore
    # share the same ordered list of the first min_hits-1 gaps.
    buckets = defaultdict(list)
    def gaps(i):
        return tuple(p[j]-p[j-1] for j in range(i+1,i+min_hits))
    for i in range(m-2*min_hits+1):
        key = gaps(i)
        buckets[key].append(i)
    for bucket in buckets.values():
        for u,j in enumerate(bucket):
            # i + 3*(j-i) <= m, j-i >= min_hits
            start = bisect_left(bucket,(3*j-m+1)//2,0,u)
            for pos in range(start,u):
                i = bucket[pos]
                if j-i < min_hits:
                    break
                verify(i,j-i)
    return sorted(accepted)


def literal(first):
    """Control with no gap indexing, no rank boundary shortcut and no sieve for ranks."""
    n = len(first)-1
    def prime(x):
        return x>=2 and all(x%d for d in range(2,isqrt(x)+1))
    k=0
    a=[]
    for hit in first:
        k += hit
        a.append((hit,prime(k)))
    out=[]
    for s in range(1,n+1):
        for w in range(1,(n+1-s)//3+1):
            bar=a[s:s+w]
            if (bar == a[s+w:s+2*w] == a[s+2*w:s+3*w]
                    and any(y for x,y in bar) and any(x for x,y in bar)):
                out.append((s,w,sum(x for x,y in bar)))
    return out


def controls():
    # Exercise all short binary tracks and force the indexed path at r=2.
    for word in range(1<<11):
        pattern=bytearray([0]+[(word>>i)&1 for i in range(11)])
        expected=literal(pattern)
        if expected!=search(11,pattern,2):
            raise ValueError(("binary control",word))
    # Synthetic score with six hits per bar, including leading rests.
    # Find a repeated mask directly, independent of the search.
    p=sieve(2000)
    k=next(i for i in range(1,len(p)-18) if 1 in p[i:i+6] and
           p[i:i+6]==p[i+6:i+12]==p[i+12:i+18] and p[i-1]==p[i+5])
    score=bytearray([0]+[1]*(k-1)+[0,1,1,0,1,0,1,0,1,1,0]*3+[0,0,1])
    trial=search(len(score)-1,score)
    if trial!=literal(score) or (k,11,6) not in trial:
        raise ValueError("index or leading-rest control")
    for limit in (22,68,512,1024):
        low=sieve(limit)
        if search(limit,low)!=literal(low):
            raise ValueError(("integer control",limit))
    return {"binary_tracks":2048,"positive_indexed_control":[k,11,6],"literal_through":1024}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--limit",type=int,default=10_000_000)
    n=p.parse_args().limit
    if n<2:
        raise ValueError("choose a limit of at least 2")
    control=controls()
    low=sieve(n)
    print(json.dumps({"inclusive_limit":n,"primes":sum(low),"controls":control,
                      "triples_start_width_hits":search(n,low)},indent=2))
