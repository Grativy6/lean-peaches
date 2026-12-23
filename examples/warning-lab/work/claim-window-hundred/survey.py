"""Replay all 171 tables via Pascal, then try removing a question. Python 3.11+."""
from math import gcd,lcm,isqrt,comb,prod
from pathlib import Path
from collections import Counter
import json

root=Path(__file__).resolve().parent
R=[*range(17),32]
D=json.loads((root/'tables.json').read_bytes())
M=int(D['final'])
m=int(D['start'])
Q=[s['primes'] for s in D['stages']]
T={p['q']:(p['d'],int(p['image'],16))for p in D['tables']}
def need(h,why):
    if not h:raise ValueError(why)
def prime(q):
    return q>=2 and all(q%i for i in range(2,isqrt(q)+1))
def ok(q,b):
    d,img=T[q]
    return (img>>pow(2,b%d,q))&1

def check_tables():
    need(M==lcm(*range(1,101)) and m==lcm(*range(1,33)),'period')
    need(len(T)==len(D['tables'])==171 and sorted(sum(Q,[]))==sorted(T),'panels')
    need(sum(T)==641043,'rows')
    B=2**210;top=B**16
    for q,(d,image) in T.items():
        need(16<q<16384 and prime(q) and q**15<B and d>0 and pow(2,d,q)==1,q)
        need(all(pow(2,d//p,q)!=1 for p in range(2,d+1) if d%p==0 and prime(p)),q)
        # Ascending partial sums at row 0. Read before updating in descending index order.
        a=[1]*17;seen=0;packed=sum(B**j for j in range(17))
        for x in range(q):
            need(packed//top==a[16],(q,x,'packing'))
            seen|=1<<(a[16]%q)
            if x in (0,1,16,17,33,q-1):
                need(a[16]==sum(comb(x,j) for j in range(17)),'spot')
            for j in range(16,0,-1):a[j]+=a[j-1]
            packed+=B*(packed%top)
        need(seen==image,(q,'image'))
    print('PASS',len(T),'tables',sum(T),'rows via separate partial sums and packed states')
def extend(b,j,skip):
    if j==len(Q):
        yield b
        return
    s=D['stages'][j];P=int(s['period'])
    for e in range(s['factor']):
        c=b+P*e
        if all(ok(q,c) for q in Q[j] if q not in skip):
            yield from extend(c,j+1,skip)

def aliases(qs):
    j=next(j for j,v in enumerate(Q) if qs.intersection(v))
    s=D['stages'][j];P=int(s['period'])
    for r in R:
        for i in range(1,s['factor']):
            b=r+P*i
            if all(ok(q,b) for q in Q[j] if q not in qs):
                yield from extend(b,j+1,qs)
def verify_alias(b,dropped):
    need(0<=b<M and b%m in R and b not in R,'seed')
    need({q for q in T if not ok(q,b)}==dropped,(b,dropped))
def removals():
    # With all earlier stages intact, only the earliest affected stage can depart from R.
    captions=[];P=m
    for j,s in enumerate(D['stages']):
        f=s['factor']
        need(P==int(s['period']) and prime(f),'link')
        for q in Q[j]:
            d=T[q][0]
            need(P%d and P*f%d==0 and all(ok(q,r) for r in R),q)
        singles={q:[] for q in Q[j]}
        count=Counter()
        for i in range(1,f):
            for r in R:
                b=r+P*i
                failed=[q for q in Q[j] if not ok(q,b)]
                need(failed,(j,i,r))
                count[len(failed)]+=1
                if len(failed)==1:singles[failed[0]].append([r,i])
        need(all(singles.values()),'dispensable within stage')
        captions.append(dict(f=f,period=str(P),primes=Q[j],attempts=sum(count.values()),
             singles=singles,cost=sum(Q[j]),hist=sorted(count.items())))
        P*=f
    need(P==M and sum(c['attempts'] for c in captions)==16110,'chain')
    misses={}
    for q in sorted(T):
        b=next(aliases({q}),None)
        if b is not None:
            verify_alias(b,{q})
            misses[q]=str(b)
    pair={739,821}
    need(set(T)-set(misses)==pair,'single')
    twins=list(aliases(pair))
    need(len(set(twins))==len(twins)==5 and len({b%m for b in twins})==4,'double')
    for b in twins:verify_alias(b,pair)
    print('PASS 16110 new positions, 169 single losses and one coupled pair')
    print('If both are dropped',twins)
    return captions,misses,list(map(str,twins))

def expense():
    small=[p for p in range(2,101) if prime(p)]
    def val(t,p):
        e=0
        while t%p==0:e+=1;t//=p
        return e
    card=Counter();bill={}
    for a in range(17,101):
        if a==32:continue
        need(not any(r%a==0 for r in R if r) and M%a==0,a)
        t=M//a;v=[val(t,p) for p in small]
        need(prod(p**e for p,e in zip(small,v))==t and v.count(0)<=1,a)
        need(all((e==0)==(a%p**val(M,p)==0) for p,e in zip(small,v)),a)
        card[25-v.count(0)]+=1
        bill[a]=[str(t),v]
    need(len(small)==25 and len(bill)==83 and M%32==0,'band')
    print('PASS cofactor price for 83 eligible multipliers',sorted(card.items()))
    return dict(primes=small,prices=bill)

def quiz():
    keys=[2,3,4,5,7,8,9,11,13,16,32]
    def sig(b,ks):return tuple(b%k==0 for k in ks)
    need(lcm(*keys)==1441440 and M%lcm(*keys)==0 and len({sig(b,keys) for b in R})==18,'grid')
    for k in keys:
        p=next(x for x in range(2,k+1) if k%x==0)
        rest=[x for x in keys if x!=k]
        need(k//p in R and k in R and sig(k,rest)==sig(k//p,rest),k)
    tree=[2,[4,[8,[16,[32,[3,0,32],16],8],[3,12,4]],[3,6,[5,10,[7,14,2]]]],
            [3,[9,9,[5,15,3]],[5,5,[7,7,[11,11,[13,13,1]]]]]]
    routes={}
    for r in R:
        path=[];u=tree;remain=R
        while type(u)==list:
            q,y,n=u;yes=r%q==0
            remain=[b for b in remain if (b%q==0)==yes]
            path.append([q,yes,remain])
            u=y if yes else n
        need(u==r and remain==[r] and len(path)<=6,(r,path))
        routes[r]=path
    need([z[0] for z in routes[1]]==[2,3,5,7,11,13],'one')
    print('PASS fixed tests and all 18 branches, depths',sorted(Counter(map(len,routes.values())).items()))
    return dict(keys=keys,routes=routes)

def main():
    check_tables()
    stages,witnesses,pair=removals()
    result=dict(old=str(m),final=str(M),stages=stages,witnesses=witnesses,pair=pair,
                gates={q:[d,hex(img)] for q,(d,img) in T.items()},**expense(),**quiz())
    raw=(json.dumps(result,separators=(',',':'))+'\n').encode()
    p=root/'cells.json'
    if not p.exists():
        with p.open('xb') as out:out.write(raw)
    need(raw==p.read_bytes(),'dataset')
    print('PASS embedded inputs',len(raw),'bytes')
if __name__=='__main__':main()
