"""Finite prefix comparisons and the two boundary states for the tail proof.
See finite.md for the cut argument and end.md for the use of the two states.
"""
from collections import defaultdict
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"single-supplier"))
from paths import up, down, kill_zero, norm2, count, shape, word, walk, all_shapes

# Root enclosure proved independently in root.py.
LO,HI,DEN = 403960177,403960178,10**8
MAX=523
K=10**9
CUT=113*K//1000
BOT=[LO**i for i in range(2*MAX+1)]
TOP=[HI**i for i in range(2*MAX+1)]
UNIT=[DEN**i for i in range(2*MAX+1)]


def dual(s):
    return s[::-1].translate(str.maketrans("UD","DU"))


def value(f):
    return norm2(f,2)


def fall(f):
    return down(f,2)


def prefix(p,k):
    return "UD"*p+"D"+"UUDD"*k


def center(p,q,k):
    return prefix(p,k)+dual(prefix(q,0))


def end_row(p):
    f=(1,)
    for _ in range(p):
        f=fall(kill_zero(up(f)))
    return fall(f)


def pair(f):
    return fall(fall(kill_zero(up(up(f)))))


def seeds():
    # These lower bounds are actual admissible words.
    lower=[comb(2*d,d) for d in range(MAX+1)]
    cost={}
    for p in range(4):
        f=end_row(p)
        for k in range(MAX//2+1):
            for q in range(4):
                d=p+q+1+2*k
                if d>MAX:
                    continue
                g=end_row(q)
                v=f[0]*g[0]+2*sum(x*y for x,y in zip(f[1:],g[1:]))
                cost[center(p,q,k)]=v
                lower[d]=max(lower[d],v)
            f=pair(f)
    return lower,cost


def branches(f,mode,h):
    # Yield legal next complete tokens, recording both phase and balance.
    if mode=="rise":
        for length in range(1,min(3,1-h)+1):
            f=up(f)
            yield kill_zero(f),"fall",h+length,"U"*length
        if h+4<=1:
            yield f,"rise",h+3,"UUU"
    elif mode=="fall":
        for length in range(1,4):
            f=fall(f)
            yield f,"valley",h-length,"D"*length
    elif mode=="valley":
        yield from branches(f,"rise",h)
        yield fall(fall(fall(f))),"valley",h-3,"DDD"
    else:
        raise ValueError(mode)


def upper(f,j):
    return (K*value(f)*UNIT[j]+BOT[j]-1)//BOT[j]


def gather(tail=False):
    waiting=[((1,),"rise",0,""), ((1,),"rise",-1,"D")]
    keep=defaultdict(list)
    visits,pruned=0,0
    threshold=1135*K//10000 if tail else CUT
    assert K*UNIT[2]<threshold*BOT[2]
    while waiting:
        f,mode,h,s=waiting.pop()
        visits+=1
        j=len(s)
        assert j<=MAX
        q=upper(f,j)
        if q<=threshold:
            pruned+=1
            continue
        if tail:
            if (mode=="valley" and s in [prefix(1,129),prefix(2,129)]):
                keep[j].append((q,s))
                continue
            assert j<=MAX, (mode,h,q,s)
        else:
            keep[j].append((q,s))
            if j>=MAX:
                continue
        for row,phase,height,token in branches(f,mode,h):
            if tail or j+len(token)<=MAX:
                waiting.append((row,phase,height,s+token))
    if tail:
        for j in sorted(keep):
            print("persistent end length",j,"bounds in billionths",[q for q,_ in keep[j]])
        assert {s for batch in keep.values() for _,s in batch}=={prefix(1,129),prefix(2,129)}
        assert all(q<=113837000 for q,_ in keep[519])
        assert all(q<=116102000 for q,_ in keep[521])
    print("tail" if tail else "finite","visited",visits,"pruned",pruned)
    return keep


def candidates(d,table,lower):
    if d<=6:
        return {word(z) for z in all_shapes(d)}
    pool=sorted((x for j in range(d-2,d+1) for x in table[j]),reverse=True)
    # A discarded side cannot tie even with the largest possible other side.
    limit=(lower*K)**2*UNIT[2*d]//TOP[2*d]
    assert pool and limit>pool[0][0]*CUT, (d,pool[0][0],limit)
    found=set()
    for q,x in pool:
        if q*pool[0][0]<limit:break
        for r,y in pool:
            if q*r<limit:break
            for fill in product("UD",repeat=2*d-len(x)-len(y)):
                s=x+"".join(fill)+dual(y)
                if s.count("U")!=d:
                    continue
                if any(i-j>j+1 for j,i in enumerate(k for k,ch in enumerate(s) if ch=="D")):
                    continue
                found.add(s)
    return found


def describe(s):
    if s=="UD"*(len(s)//2):
        return "full"
    for p,q in product(range(7),repeat=2):
        k=(len(s)//2-1-p-q)//2
        if k>=0 and s==center(p,q,k):
            return f"{p}/{q}"
    return s


def run():
    gather(True)
    lower,cost=seeds()
    table=gather()
    winners=[]
    total=0
    histogram=defaultdict(list)
    for d in range(MAX+1):
        options=candidates(d,table,lower[d])
        total+=len(options)
        def exact(s):
            if d>35 and s in cost:
                return cost[s]
            v=count(shape(s),2)
            if s in cost:
                assert v==cost[s]
            return v
        scores=[(exact(s),s) for s in options]
        best=max(v for v,_ in scores)
        assert best>=lower[d]
        chosen=sorted(s for v,s in scores if v==best)
        histogram[tuple(sorted(map(describe,chosen)))].append(d)
        winners.append((best,tuple(chosen)))
    for key,indices in histogram.items():
        step=indices[1]-indices[0] if len(indices)>1 else 1
        print(key, indices if len(indices)<12 or indices!=list(range(indices[0],indices[-1]+1,step))
                else (indices[0],indices[-1],"step",step))
    print("lengths",len(winners),"complete candidates",total)
    print("winners digest",sha256(repr(winners).encode()).hexdigest())
    return winners


if __name__=="__main__":
    run()
