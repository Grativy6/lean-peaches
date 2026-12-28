"""Two readings at each of 43 cuts. Resolve relative orientation, with witnesses.
A link [i,j,b] says the first samples at positions i and j used the same state (0) or opposite states (1).
"""
from pathlib import Path
from collections import deque
import json,sys
CUTS=range(43)
FORMAT='switch-scope/1'
def cls(i):return i-14 if 15<=i<=27 else 0
def mirror():return [[cls(i),13-cls(i)]for i in CUTS]
def links():return [[i,41-i if 15<=i<=20 else 27,0]for i in CUTS if i<=20 or i>=28]
def sheet(pairs,checks):return dict(format=FORMAT,pairs=pairs,links=checks)
def require(x,msg):
    if not x:raise ValueError(msg)
def load(raw):
    require(len(raw)<=65536,'file too large')
    def obj(kvs):
        out=dict(kvs);require(len(out)==len(kvs),'repeated field')
        return out
    return json.loads(raw,object_pairs_hook=obj)
def small(i,limit):return type(i)==int and 0<=i<limit
def validate(data):
    require(type(data)==dict and set(data)=={'format','pairs','links'}and data['format']==FORMAT,'expected switch-scope/1')
    pairs=data['pairs'];facts=data['links']
    require(type(pairs)==list and len(pairs)==43,'expected 43 ordered pairs of sample marks')
    require(all(type(xs)==list and len(xs)==2 and all(small(i,32)for i in xs)for xs in pairs),'invalid sample')
    require(type(facts)==list and len(facts)<=4096,'invalid link count')
    for link in facts:
        require(type(link)==list and len(link)==3 and small(link[0],43)and small(link[1],43)and small(link[2],2),'bad link')
    return pairs,facts
def demands(pairs):
    for i in CUTS:
        for j in range(i+1,43):
            if cls(i)==cls(j):continue
            for a,x in enumerate(pairs[i]):
                for b,y in enumerate(pairs[j]):
                    if x==y:yield [i,j,1^a^b]
def walk(edges):
    adj=[[]for _ in CUTS]
    for k,(x,y,b)in enumerate(edges):
        adj[x].append((y,b,k));adj[y].append((x,b,k))
    v=[None]*43;group=[None]*43;paths=[[]for _ in CUTS];count=0
    for i in CUTS:
        if v[i] is not None:continue
        v[i]=0;group[i]=i;queue=deque([i]);count+=1
        while queue:
            x=queue.popleft()
            for y,b,k in adj[x]:
                if v[y] is None:
                    v[y]=v[x]^b;group[y]=i;paths[y]=paths[x]+[k];queue.append(y)
                elif v[y]!=(v[x]^b):
                    # Sorted symmetric difference cancels a shared prefix.
                    cycle=sorted(set(paths[y])^set(paths[x])^{k})
                    return 0,None,None,cycle
    return 1<<count,v,group,[]
def collision(pairs,v):
    for b in (0,1):
        seen={}
        for i,items in enumerate(pairs):
            x=items[v[i]^b]
            if x in seen and cls(i)!=cls(seen[x]):
                return {'state':b,'mark':x,'cuts':[seen[x],i]}
            seen[x]=i
    return None
def explain(data):
    pairs,facts=validate(data)
    possible,base,part,fail=walk(facts)
    needed=list(demands(pairs))
    valid,good,_,broken=walk(facts+needed)
    status='inconsistent'if not possible else'broken'if not valid else'clear'if possible==valid else'open'
    out=dict(status=status,assignments=possible,qualifying=valid,blind=('unresolved'if not possible else'no'if needed else'yes'))
    def repr_cycle(index):
        return [{'source':'observation'if i<len(facts)else'separation','edge':(facts+needed)[i]}for i in index]
    if not possible:
        out['cycle']=repr_cycle(fail);return out
    if valid:
        require(collision(pairs,good)is None,'wrong good witness')
        out['good']=good
    if not valid:out['cycle']=repr_cycle(broken)
    if valid<possible:
        bad=base[:]
        if collision(pairs,base)is None:
            c=next(i for i,j,b in needed if part[i]!=part[j])
            bad=[v^int(part[k]==part[c])for k,v in enumerate(base)]
        issue=collision(pairs,bad)
        require(issue is not None,'missing bad witness')
        out.update(bad=bad,collision=issue)
    if status=='open':
        out['missingComparisons']=(possible//valid).bit_length()-1
    return out
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('usage: python3 -B scope.py path/to/evidence.json')
    try:
        with Path(sys.argv[1]).open('rb')as fh:obj=load(fh.read(65537))
        result=explain(obj);print(json.dumps(result,indent=2))
        sys.exit({'clear':0,'open':1,'broken':1,'inconsistent':3}[result['status']])
    except (ValueError,OSError,RecursionError)as e:
        print(json.dumps(dict(status='invalid',reason=str(e))));sys.exit(2)
