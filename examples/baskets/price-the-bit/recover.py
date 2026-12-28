"""Recover interval-path edges from anonymous card families. Deterministic checks only."""
from itertools import combinations
from functools import lru_cache,reduce
from operator import and_
from math import comb
from collections import Counter

def parts(n,m=2):
    if n==0:yield ()
    for i in range(m,n+1):
        for tail in parts(n-i,i):yield (i,)+tail

@lru_cache(None)
def covers(n,max_count):
    # Build every binary incidence word with no adjacent pair of unmarked drawers.
    def walk(i,word,count,prev):
        if i==n:
            yield word,count
            return
        if prev:yield from walk(i+1,word,count,False)
        if count<max_count:yield from walk(i+1,word|1<<i,count+1,True)
    return list(walk(0,0,0,True))

def cards(blocks,cap,offset=0):
    if not blocks:
        yield 0
        return
    d=blocks[0]
    spare=cap-sum(x//2 for x in blocks[1:])
    for tag,price in covers(d,spare):
        for other in cards(blocks[1:],cap-price,offset+d):
            yield (tag<<offset)|other

def edges(blocks):
    j=0
    for n in blocks:
        for i in range(n-1):yield (j+i,j+i+1)
        j+=n

def recover(n,vs):
    m=min(v.bit_count() for v in vs)
    forced=reduce(and_,[v for v in vs if v.bit_count()==m])
    graph=[]
    for i,j in combinations(range(n),2):
        pair=(1<<i)|(1<<j)
        if forced&pair==pair:continue
        if all(v&pair for v in vs):graph.append((i,j))
    return set(graph)

def relabel(n,i):return (2*i+1)%n

def permute(n,v):
    return sum(1<<relabel(n,i) for i in range(n) if v&(1<<i))

def components(n,graph):
    todo=set(range(n));out=[]
    while todo:
        group={todo.pop()}
        changed=True
        while changed:
            changed=False
            for i,j in graph:
                if i in group and j not in group or j in group and i not in group:
                    group.update([i,j]);changed=True
        todo-=group
        out.append(len(group))
    return tuple(sorted(out))

def test():
    counts=Counter()
    for n in range(9,24,2):
        k=(n-1)//2
        types=0;reserved=[]
        for bs in parts(n):
            types+=1
            vs=list(cards(bs,k))
            assert len(set(vs))==len(vs)>0
            c=min(v.bit_count() for v in vs)
            assert c==sum(v//2 for v in bs)
            # Pairwise agreement follows from edge coverage. Directly check smaller families too.
            if n<=17:assert all(x&y for x,y in combinations(vs,2))
            if reduce(and_,vs):
                assert sum(v%2 for v in bs)==1
                counts['one_odd']+=1
                continue
            assert sum(v%2 for v in bs)>=3
            assert recover(n,vs)==set(edges(bs))
            scrambled=[permute(n,v) for v in vs]
            hidden=recover(n,scrambled)
            assert hidden=={tuple(sorted([relabel(n,i),relabel(n,j)])) for i,j in edges(bs)}
            assert components(n,hidden)==bs
            counts['wins']+=1
            counts['cards']+=len(vs)
            counts['edge_tests']+=2*comb(n,2)
            small=sum(v.bit_count()==c for v in vs)
            if n<=13:print(n,bs,'smallest',c,'number',small,'total',len(vs))
            reserved.append((bs,len(vs),c,small))
        same=Counter((b,m,s) for _,b,m,s in reserved)
        ties=sum(comb(k,2) for k in same.values())
        print('N',n,'tested',types,'distinct winning types',len(reserved),'pairs tied on these three statistics',ties)
        if ties and 'tie' not in counts:
            u=next((b,m,s) for (b,m,s),v in same.items() if v>1)
            print('FIRST TIE',n,u,[bs for bs,b,m,s in reserved if (b,m,s)==u])
            counts['tie']=n
    print('PASS',dict(counts))

if __name__=='__main__':test()
