"""A second reading of four prior studies. Give original Rust binaries the same labelled menus."""
from readers import desk,here,build,sha,need,TemporaryDirectory,check,visit,emit,hashlib,sys
from itertools import product,combinations
from collections import defaultdict
dirs=dict(enumerate('the-odd-receipt repeat-business two-dates-at-a-time the-date-you-skipped'.split(),24))
sources=dict(enumerate('partner dispatch calendar ledger'.split(),24))
def ring(n,i,k):return (i+(-1,1)[k])%n
def labels(n,i,word):return tuple(frozenset((i,ring(n,i,int(v)))) for v in word)
def num(a):return sum(1<<i for i in set(a))
def clean(xs):return ' '.join(map(str,xs))
def csv(xs):return ','.join(map(str,xs))or'-'
def invalid(*xs):
    for x in xs:yield x,'invalid'
def signal(rows,public):
    def possible(i,j,mask):
        # Every rival must be an endpoint in every omitted pair.
        if mask.bit_count()>1:return 1<<i
        owners={i}
        for k in ([mask.bit_length()-1] if mask else range(len(rows))):
            for pos,other in enumerate(rows[k]):
                if (not public or j==pos) and other==(1<<i if mask else 0):owners.add(k)
        return num(owners)
    msg=clean(['public'if public else'private',len(rows),*map(csv,rows)])
    return msg,clean(csv(possible(i,j,x)for j,x in enumerate(row))for i,row in enumerate(rows))
def partner():
    for n in (3,4):
        for xs in product(*[[v for v in range(1<<n) if not v>>i&1] for i in range(n)]):
            yield signal([[x]for x in xs],False)
    for n in [3,4,5,6,7,17,64]:
        for order in (range(1<<n) if n<8 else [0,1,(1<<n)-1]):
            for public in (False,True):
                yield signal([[1<<ring(n,i,(order>>i&1)^v)for v in (0,1)]for i in range(n)],public)
    yield from invalid('private 3 0 0','private 3 1 0 0','public 3 0 0 0 0','private 2 0 0','private 3 0 0 8','public 3 00 0 0','')
def scripts(t,mode):
    for bits in product([0,1],repeat=t):
        if mode=='free' or (mode=='held' and len(set(bits))==1) or (mode=='clockwise' and all(bits)) or (mode=='alternate' and all(x!=y for x,y in zip(bits,bits[1:]))):
            yield bits
def dispatch():
    for n in [3,4,5,6,17]:
        turns=[None]+(list(combinations(range(n),2)) if n<17 else [(0,1),(0,n-1),(1,n-1)])
        for mode in ['free','held','clockwise','alternate']:
            pool=defaultdict(set)
            for i in range(n):
                for seq in scripts(3,mode):
                    seen=labels(n,i,seq)
                    for visible in product((0,1),repeat=3):
                        path=tuple(num(v)if b else '-' for v,b in zip(seen,visible))
                        for k in range(4):pool[path[:k]].add(i)
            for obs in product(turns,repeat=3):
                tag=tuple(num(p)if p else '-' for p in obs)
                yield clean([n,mode,*tag]),clean(num(pool[tag[:k]])for k in range(4))
    yield from invalid('','17 held 1','3 free 6 06','5 held 32','3 bad 3','17 1/999999 -','2 free 3')
def reach(p,links):
    group={p}
    while True:
        prev=len(group)
        for a,b in links:
            if a in group or b in group:group.update((a,b))
        if len(group)==prev:return group
def schedule(t,edges):
    kept=[];forest=[]
    for j,(a,b)in enumerate(edges):
        if b not in reach(a,forest):
            forest.append((a,b));kept.append(j+1)
    seen=reach(1,edges)
    s=''.join('0' if i in seen else '1'for i in range(1,t+1))
    extra=[]
    for i in range(2,t+1):
        if i not in seen:
            extra.append('1-'+str(i));seen.update(reach(i,edges))
    need(len(kept)+len(extra)==t-1,'forest budget')
    return clean([t,*(f'{a}-{b}'for a,b in edges)]),clean(['split'if extra else'linked',s,csv(kept),csv(extra)])
def calendar():
    for t in range(2,7):
        pairs=list(combinations(range(1,t+1),2))
        for bits in product((0,1),repeat=len(pairs)):
            yield schedule(t,[p for p,b in zip(pairs,bits)if b])
    split=[(i,j)for i,j in combinations(range(1,18),2)if (i<9)==(j<9)]
    for e in [split,split+[(1,9)],[(1,x) for x in range(2,18)],[(1,2),(2,1),(2,2)],[(2,1)]*4096]:
        yield schedule(17,e)
    yield from invalid('','0','1','2 1-0','2 1-3','3 1-','3 1-02','65')
def report(n,actual,menu):
    pack=lambda x:f'{x[0]+1}:{x[1]}'
    msg=clean([n,pack(actual),*map(pack,menu)])
    seen=labels(n,*actual)
    allowed=[(p,labels(n,i,bits)) for p,(i,bits)in enumerate(menu,1) if i!=actual[0]]
    def witness(drop):
        return next((j for j,row in allowed if all(a==b for d,(a,b)in enumerate(zip(seen,row,strict=True)) if drop!=d)),0)
    full=witness(None)
    if full:return msg,'full '+str(full)
    w=[witness(d)for d in range(len(seen))]
    return msg,clean(['trap' if all(w)else'gap',*w])
def triangle():
    return [(0,'111'),(1,'100'),(1,'010'),(1,'001')]
def ledger():
    for t in (2,3):
        words=[''.join(b)for b in product('01',repeat=t)]
        menu=list(product([1,2] if t==2 else [1],words))
        for actual in words:
            for bits in product((False,True),repeat=len(menu)):
                yield report(5,(0,actual),[r for r,b in zip(menu,bits) if b])
    for r in triangle():yield report(5,r,[x for x in triangle() if r!=x])
    for t in (3,5,17,64,128):
        rows=[(1,'0'*i+'1'+'0'*(t-1-i))for i in range(t)]
        for menu in [rows,rows[1:],rows+[(1,'0'*t)]]:
            yield report(17,(0,'1'*t),menu)
    yield from invalid('','4 1:0','4 1:00 2:010','3 0:00','5 1:2','5 6:11','3 1:00 1:1x')
def main(b):
    table={24:partner,25:dispatch,26:calendar,27:ledger}
    pairs=list(table[b]());req,ans=map(list,zip(*pairs,strict=True))
    probe={24:'private 5 16,2 1,4 2,8 4,16 8,1',25:'5 free 3 17 -',26:'3 1-2 2-3',
        27:'5 1:111 2:100 2:010 2:001'}[b]
    pos=req.index(probe)
    src=desk/dirs[b]/'rust'/(sources[b]+'.rs')
    digest=hashlib.sha256();visit(digest,req,ans)
    with TemporaryDirectory()as temp:
        for level in (0,3):
            exe=build(temp,src,level)
            check(exe,req,ans,pos)
    emit(dict(b=b,folder=dirs[b],requests=len(req),unique=len(set(req)),invalid=ans.count('invalid'),
        digest=digest.hexdigest(),source={p.name:sha(p) for p in [src,here/'relay.py',here/'readers.py',desk/'quiet-line/compare.py']},
        control=dict(index=pos+1,request=req[pos],answer=ans[pos]),levels=[0,3],orders=['forward','reverse']),
        'rows'+str(b)+'.json')
if __name__=='__main__':main(int(sys.argv[1]))
