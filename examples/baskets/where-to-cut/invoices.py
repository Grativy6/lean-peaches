"""A second reading of the eight quote studies. All amounts are already comparison flags."""
from transport import here,desk,need,sha,visit,TemporaryDirectory,check,emit,build,sys,hashlib
from itertools import product,combinations,permutations
from collections import Counter
from functools import lru_cache

paths=dict(enumerate('which-quote no-shorter-list one-line-withheld how-many-blanks one-shared-term which-quotes-matter first-lost-match all-essential'.split(),28))
rust=dict(enumerate('invoice branches veil group compare keep audit orders'.split(),28))
def src(b):return desk/paths[b]/'rust'/(rust[b]+'.rs')
def row(xs):return ' '.join(map(str,xs))
def comma(xs):return ','.join(map(str,xs))or'-'
def bad(*lines):
    for q in lines:yield q,'invalid'
def bits(t,m):return ''.join(str(m>>j&1)for j in range(t))or'-'
def text(t,a):return row([t,*(bits(t,x)for x in a)])
def mask(ids):return sum(1<<i for i in ids)
def family(t):
    for k in range(t+1):yield from combinations(range(t),k)
def charts(high=3,extra=False):
    for t in range(high+1):
        for n in range(4):yield from ((t,a)for a in product(range(1<<t),repeat=n))
    if extra:yield from ((4,a)for a in product(range(16),repeat=3))
@lru_cache(maxsize=50000)
def best(t,a):
    for k in range(t+1):
        wins=[mask(q) for q in combinations(range(t),k)
              if all(any(word>>i&1 for i in q)for word in a)]
        if wins:return (k,min(wins),len(wins))
    return (None,None,None)
def minimum(t,a):
    k,w,n=best(t,a)
    if k is None:return row(['match',*(j+1 for j,x in enumerate(a) if x==0)])
    return row(['conflict',k,w,n,*(next(j+1 for j,x in enumerate(a)if not (x&(w^(1<<i))))
                                for i in range(t) if w>>i&1)])
def invoice():
    for t,a in charts(extra=True):yield text(t,a),minimum(t,a)
    for t,a in [(4,(1,2,4)),(4,(3,5,6)),(4,(0,1,0,8)),(17,(1,2,4,8)),(17,(1,2,16384,65536,3))]:
        if t!=4 or len(a)!=3:yield text(t,a),minimum(t,a)
    yield from bad('','18','03 010','1 01','0 0','1 2','1'+' 0'*65)

def proof(t,a,k):
    # Draw the whole finite truth table, including unreachable subsets.
    owners={mask(v):next((j+1 for j,x in enumerate(a)if not x&mask(v)),None)
            for v in family(t)if len(v)<=k}
    lost=[s for s,o in owners.items()if o is None]
    if lost:return 'refute '+str(min(lost))
    def needed(s):
        if s==0:return True
        return any(needed(s^(1<<i)) and a[owners[s^(1<<i)]-1]>>i&1 for i in range(t)if s>>i&1)
    return row(['ok',*(f'{s}:{owners[s]}'for s in sorted(owners)if needed(s))])
def branches():
    for t,a in list(charts())+[(4,(1,2,4)),(4,(3,5,6)),(5,(3,5,6,9)),(6,(3,10,17,9,26))]:
        for k in range(t+1):
            yield str(k)+' '+text(t,a),proof(t,a,k)
    yield from bad('','1 0 -','0 1 -','0 03','0 18','00 1 1','1 1 1x')

def expand(a,x):return tuple(2*v+(x>>i&1)for i,v in enumerate(a))
def spectrum(t,a,h,shared=False):
    n=len(a);domain=[0,2**n-1] if shared else range(2**n)
    choices=set()
    for cols in product(domain,repeat=h):
        w=a
        for x in cols:w=expand(w,x)
        choices.add(best(t+h,w)[0])
    return choices
def veil():
    for t,a in charts():
        if not a:continue
        costs={x:best(t+1,expand(a,x))[0]for x in range(1<<len(a))}
        high=max(c for c in costs.values()if c is not None)
        # Canonical completion for each price is the first one on the prefix path.
        z=mask(j for j,v in enumerate(a)if not v)
        path=[z | ((1<<j)-1) for j in range(len(a)+1)]
        offers=[f'{p}:'+bits(len(a),next(x for x in path if costs[x]==p))for p in range(high,0,-1)]
        need(set(costs.values())-{None}==set(range(1,high+1)),'hole')
        yield text(t,a),row(['open' if None in costs.values()else 'conflict',high,*offers])
    yield from bad('','0','01 0','0 1','1 01','17 00000000000000000','1 3')
def visible():
    for t,a in charts():
        if not a:continue
        order=sorted(range(len(a)),key=lambda i: not a[i])
        good=tuple(x for x in a if x)
        u=best(t,good)[0];z=len(a)-len(good)
        for h in (1,2):
            costs=spectrum(t,a,h)
            need((None in costs)==bool(z) and costs-{None}==set(range(1,u+min(h,z)+1)),'profile')
        yield text(t,a),row([len(good),z,comma(i+1 for i in order),comma(order.index(i)+1 for i in range(len(a)))])
    yield from bad('','1','0 0','1 -','00 -','18 1','2 001')
def common():
    # Test each profile using a visible sheet with one dedicated conflict for each stale quote.
    for n in range(1,5):
        for u in range(n+1):
            a=tuple([1<<i for i in range(u)]+[0]*(n-u))
            for h in range(1,4 if n<=3 else 3):
                x=spectrum(u,a,h);y=spectrum(u,a,h,True)
                need((None in x)==(None in y),'match option')
                yield row(['profile',u,n-u,h]),row(['open'if None in x else'conflict',comma(sorted(x-{None})),
                    comma(sorted(y-{None})),'same'if x==y else'different'])
    for n in range(1,5):
        for h in range(3):
            for vs in product(range(1<<n),repeat=h):
                out='unchanged'
                for j,x in enumerate(vs):
                    if x==2**n-1:
                        out=f'one {j+1}';break
                    if x and out=='unchanged':
                        out=f'challenge {j+1} '+bits(n,(1<<n)-1-x)
                yield row(['block',n,*(bits(n,x)for x in vs)]),out
    yield from bad('','profile 0 0 1','profile 1 0 0','profile 2 63 3','block 0','block 1 10','block 3 1x0')

def partitions(n):
    # Restricted growth words give one numbering per partition of the quote identities.
    if n==0:yield ();return
    for tags in partitions(n-1):
        for c in range(1,max(tags,default=0)+2):yield tags+(c,)
def histories(t,a,g):
    # Each query keeps an arbitrary subset of visible items and allows any subset
    # of groups through a hypothetical hidden item. With every group, omit that item.
    material=[]
    for j in range(1<<max(g,default=0)):
        for v in range(1<<t):
            possible={i for i,c in enumerate(g)if j>>(c-1)&1 and not v&a[i]}
            if possible:material.append((v,j,possible))
    return material
def copies():
    for t in range(3):
        for n in range(4):
            for a in product(range(1<<t),repeat=n):
                for g in partitions(n):yield t,a,g
    yield 2,(1,2,0,0),(1,1,2,1)
    yield 2,(1,2,3,1),(1,1,1,2)
    yield 3,(1,6,7,1),(1,2,1,1)
    yield 3,(2,4,1,0),(1,1,1,1)
def orderwire(t,a,g,selected):
    keep='best' if selected is None else comma(i+1 for i in selected)
    return row([t,keep,*(f'{c}:'+bits(t,x)for c,x in zip(g,a,strict=True))])
def shrinking():
    for t,a,g in copies():
        n=len(a);obs=histories(t,a,g)
        retains=list(family(n))
        # Test every candidate copy against all observable queries.
        core=next(s for s in retains if all(set(s)&wins for _,_,wins in obs))
        def always(i,j):return all(i not in wins or j in wins for _,_,wins in obs)
        mapping=[next(j for j in core if always(i,j)) for i in range(n)]
        for selected in [None]+retains:
            use=selected if selected is not None else core
            lost=set().union(*(wins for _,_,wins in obs if not set(use)&wins))
            if lost:
                i=min(lost);v=(1<<t)-1-a[i]
                need(any((s,h)==(v,1<<(g[i]-1)) and not set(use)&wins for s,h,wins in obs),'bad gap')
                verdict=f'gap {i+1} {v} {g[i]}'
            else:verdict='extra' if len(use)>len(core) else 'smallest'
            yield orderwire(t,a,g,selected),row([comma(i+1 for i in core),comma(i+1 for i in mapping),verdict])
    yield from bad('','1','2 2 1:01','2 best 0:10','2 1,1 2:01','18 best','2 - 2:0')
def audit():
    for t,a,g in copies():
        n=len(a);obs=histories(t,a,g);allgroups=(1<<max(g,default=0))-1
        for selected in family(n):
            prices=[];evidence=[]
            for i in range(n):
                live=[(s,j,wins)for s,j,wins in obs if i in wins]
                costs=[(s.bit_count()+int(j!=allgroups),s+(int(j!=allgroups)<<t)) for s,j,wins in live if not set(selected)&wins]
                if costs:
                    k,w=min(costs)
                    prices.append((k,i+1,w))
                    evidence.append(str(k)+':'+str(w))
                else:
                    by=next(j for j in selected if all(j in wins for _,_,wins in live))
                    evidence.append('by'+str(by+1))
            header='loss '+row(min(prices)) if prices else 'stable'
            yield orderwire(t,a,g,selected),header+' | '+row(evidence)
    yield from bad('','1','1 best','17 -','2 1,1 2:01','3 - 65:100','2 - 2:0')
def trim(t,k,a):
    eligible=sorted((mask(s)for s in family(t)if len(s)<=k),key=lambda v:(v.bit_count(),v))
    def answers(group):return {s for s in eligible if any(not a[j]&s for j in group)}
    allsets=list(family(len(a)))
    full=answers(allsets[-1])
    valid={frozenset(s)for s in allsets if answers(s)==full}
    totals=Counter()
    for order in permutations(range(len(a))):
        active=frozenset(order)
        for i in order:
            if active-{i}in valid:active=active-{i}
        totals[mask(active)]+=1
        if order!=tuple(range(len(a))) and len(a)<4:continue
        proof=[]
        for j in sorted(active):
            private=full-answers(active-{j})
            proof.append(f'{j+1}:'+str(next(v for v in eligible if v in private)))
        yield comma(i+1 for i in order),row(['keep',*proof])
    yield None,row(['orders',*(f'{d}:{totals[d]}'for d in sorted(totals))])
def orders():
    for t,a in list(charts())+[(4,(12,10,6,9)),(4,(4,2,1,7)),(3,(0,1,3,6,0))]:
        for k in range(t+1):
            for schedule,answer in trim(t,k,a):
                head='all'if schedule is None else 'run'
                fields=[head,t,k]+([]if schedule is None else[schedule])
                yield row(fields+[bits(t,m)for m in a]),answer
    yield from bad('','run 2 1 - 00','run 2 1 1,1 00 11','all 18 1','all 0 0 0','all 1 18 0','all 2 0 00 00 00 00 00 00 00 00 00 00 00')
def main(b):
    cases=list([invoice,branches,veil,visible,common,shrinking,audit,orders][b-28]())
    req,ans=map(list,zip(*cases,strict=True))
    need(len(req)==len(set(req)),('duplicate',Counter(req).most_common(1)))
    exe=src(b)
    probe={28:'4 1000 0100 0010',29:'1 3 110 101',30:'3 100 010 001',31:'3 100 000 001',
           32:'profile 3 0 1',33:'2 1,2 1:10 1:01 1:11 2:10',34:'2 1,2,3 1:10 1:01 2:00 1:00',35:'all 4 1 0011 0101 0110 1001'}[b]
    pos=req.index(probe)
    if b==35:need(ans[req.index("run 0 0 1 -")]=="keep 1:0","wire uses one-based identities")
    digest=hashlib.sha256();visit(digest,req,ans)
    with TemporaryDirectory()as tmp:
        for level in (0,3):
            check(build(tmp,exe,level),req,ans,pos)
    data=dict(b=b,folder=paths[b],requests=len(req),invalid=ans.count('invalid'),digest=digest.hexdigest(),
      control=dict(index=pos+1,request=probe,answer=ans[pos]),levels=[0,3],orders=['forward','reverse'],
      source={p.name:sha(p)for p in [exe,here/'invoices.py',here/'transport.py',desk/'quiet-line/compare.py',desk/'one-step-away/readers.py']})
    emit(data,'rows'+str(b)+'.json')
if __name__=='__main__':main(int(sys.argv[1]))
