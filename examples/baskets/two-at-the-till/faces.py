"""Small follow-up. A graph of balanced pairs from the eight histories for 42."""
from collections import Counter
from itertools import product,combinations
import json
from pathlib import Path

def req(p,s):
    if not p:raise ValueError(s)
def canonical(s):
    return tuple(x^s[0] for x in s)
def complement(s):
    return tuple(1-x for x in s)
def split(v):
    req(len(v)==len(set(v))==8 and all(complement(s) in v for s in v),'pairs')
    reps=[s for s in v if s[-1]==0]
    req(len(reps)==4,'representatives')
    n=len(v[0])
    patterns=[canonical([s[i] for s in reps]) for i in range(n)]
    req(len(set(patterns))==7,'columns up to complement')
    buckets=[tuple(i+1 for i,col in enumerate(patterns) if sum(col)%2==p) for p in range(2)]
    size=sorted(map(len,buckets))
    req(size==[3,4],size)
    a,b=sorted(buckets,key=len)
    def projection(group):
        return Counter(tuple(s[i-1] for i in group) for s in v)
    def clique(group):
        return any(set(group)<=set(c) for c in buckets)
    for edge in combinations(range(1,n+1),2):
        counts=sorted(projection(edge).values())
        req(counts==([2,2,2,2] if clique(edge) else [1,1,3,3]),edge)
    triples=[]
    for face in combinations(range(1,n+1),3):
        distinct=len(projection(face))
        req(distinct==(8 if clique(face) else 6),face)
        if distinct==8:triples.append(face)
    req(len(triples)==5,triples)
    ext=[(*s,sum(s[i-1] for i in a)%2) for s in v]
    raw=Counter(sum(x!=y for x,y in zip(u,w)) for u,w in combinations(v,2))
    fixed=Counter(sum(x!=y for x,y in zip(u,w)) for u,w in combinations(ext,2))
    req(raw=={3:12,4:12,7:4},raw)
    req(fixed=={4:24,8:4},fixed)
    return a,b,triples,raw,fixed
if __name__=='__main__':
    root=Path(__file__).resolve().parent
    histories=[]
    for name in ['two-yes','balanced']:
        rec=json.loads((root/'examples'/name/'review.json').read_bytes())
        req((rec['k'],rec['t'])==(7,42),'wrong input')
        rows=[tuple(map(int,x[::-1])) for x in rec['all_paths']]
        require_all=[s for s in product((0,1),repeat=7) if sum(i*(1+x) for i,x in enumerate(s,1))==42]
        req(sorted(rows)==require_all,'lost history')
        if histories:req(histories==rows,'same population')
        histories=rows
    small,big,trips,raw,ext=split(histories)
    print('Invoice 42. Balanced complete subgraphs',big,small)
    print('Triples that identify the whole file',trips)
    print('Unordered Hamming distances before and after adding parity of the triangle',raw,ext)
    # Up to column order and per-column flips, seven distinct columns omit one of eight.
    words=list(product([0],[0,1],[0,1],[0,1]))
    for deleted in words:
        cols=[w for w in words if w!=deleted]
        reps=list(zip(*cols))
        split(reps+[complement(s) for s in reps])
    print('PASS direct enumeration, two original inputs and all eight missing columns')
