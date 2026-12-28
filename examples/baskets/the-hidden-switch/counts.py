"""Direct finite enumerations for the anonymous review and handoff studies."""
from transport import here,desk,build,send,check,need,sha,emit,visit,hashlib,TemporaryDirectory,sys
from itertools import product,combinations
from collections import Counter
from functools import lru_cache
import csv
dirs=dict(enumerate('picture-day two-more ledger-number total-first one-bit-past branch-manual'.split(),51))
sources=dict(enumerate('panel twomore catalog stop read drawers'.split(),51))
def src(b):return desk/dirs[b]/(sources[b]+'.rs')
def files(b):
    return [(desk/dirs[b]/(x+'.csv'))for x in {
       51:['dust','copy','short'],52:['desk'],53:['six'],54:['desk'],55:['desk'],56:['refusal','lamp','seventeen','tie','transfer']}[b]]
def read(path):
    with path.open(encoding='utf8')as f:return list(csv.reader(f))
def numbers(path):return {r[0]:tuple(map(int,r[1:]))for r in read(path)}
def show(seq):return ','.join(map(str,seq))
def word(k,n):return format(k,'0'+str(n)+'b')if n else '-'
def cost(n):return max(0,n-1).bit_length()
def comp(m,n):
    if n==1:yield (m,);return
    for k in range(m+1):
        for xs in comp(m-k,n-1):yield(k,)+xs
def limits(a,b,step):
    if sum(a)!=sum(b):return f'total {sum(a)} {sum(b)}'
    for i in range(len(b)):
        s=sum(b[:i+1]);bot=sum(a[:max(i+1-step,0)]);top=sum(a[:i+1])
        if s<bot:return f'below {i} {bot-s}'
        if s>top:return f'above {i} {s-top}'
def one(a,b):
    bad=limits(a,b,1)
    if bad:return bad
    # Old cases above cut i and new cases above i differ by those that moved upward.
    said=[sum(b[i+1:])-sum(a[i+1:])for i in range(len(a))]
    left=[a[i]-v for i,v in enumerate(said)]
    d=[0]*len(a)
    for j,count in enumerate(b):
        for p in range(len(a)):
            d[j-int(p<j)]+=count
    option='same' if all(x*len(a)==v for x,v in zip(a,d))else 'different'
    span='-'
    if len(a)==3:
        start=said[0]+left[-1];span=show([start,start+a[1]])
    return ' '.join(['fits',show(left),show(said),show(d),option,span])
def before():
    for n in range(1,5):
        for total in range(5):
            for a,b in product(comp(total,n),comp(total,n+1)):
                yield f'audit {show(a)} {show(b)}',one(a,b)
    for path in files(51):
        d=numbers(path);a=d['old'];b=d['new']
        yield f'audit {show(a)} {show(b)}',one(a,b)
    yield 'audit 1 0,0','total 1 0'

@lru_cache(None)
def ways(a,b):
    if not a:return [((),(),())]if not any(b)else[]
    sols=[]
    for stay,single,double in comp(a[0],3):
        if stay!=b[0]or single>b[1]or double>b[2]:continue
        for u,v,w in ways(a[1:],(b[1]-single,b[2]-double)+b[3:]):
            sols.append(((stay,)+u,(single,)+v,(double,)+w))
    return sols
def two(k,a,b):
    bad=limits(a,b,2)
    sol=ways(a,b)
    if bad:need(not sol,'negative condition');return bad
    bins=sorted(set(sum(s[2])for s in sol));low=bins[0];high=bins[-1]
    need(bins==list(range(low,high+1)),'non-contiguous')
    _,cap,base=next(s for s in sol if sum(s[2])==low)
    envelope=[max(s[2][i]for s in sol)for i in range(len(a))]
    peak=max(tuple(x-y for x,y in zip(s[2],base))for s in sol if sum(s[2])==high)
    select=min((sum(v for i,v in enumerate(cap)if code>>i&1),code)for code in range(1<<len(a))
         if all((code>>j)&3 for j in range(len(a)-1)))
    bills=[v*((select[1]>>i)&1)for i,v in enumerate(cap)]
    need(select[0]==high-low,'cover')
    msg=' '.join(['fits',str(low),str(high),*map(show,[base,cap,peak,bills,envelope])])
    if k<low:return msg+' low'
    if k>high:return msg+' high'
    pick=max((s for s in sol if sum(s[2])==k),key=lambda s:s[2])
    return msg+' yes '+' '.join(map(show,pick))
def second():
    for n in range(1,4):
        for total in range(5):
            for a,b in product(comp(total,n),comp(total,n+2)):
                for k in range(total+2):
                    yield f'audit {k} {show(a)} {show(b)}',two(k,a,b)
    d=numbers(files(52)[0]);a=d['old'];b=d['new']
    for k in range(10):
        yield f'audit {k} {show(a)} {show(b)}',two(k,a,b)
    yield 'audit 1 1 0,0,0','total 1 0'

def catalog():
    d=numbers(files(53)[0]);a=d['old'];b=d['new']
    cap=min(ways(a,b),key=lambda s:sum(s[2]))[1]
    for caps in [v for n in range(1,6)for v in product(range(3),repeat=n)]+[cap]:
        name=show(caps)
        rows=[z+(0,)for z in product(*(range(c+1)for c in caps[:-1]))
           if all(u+v<=c for u,v,c in zip((0,)+z,z+(0,),caps))]
        bins=Counter(map(sum,rows))
        yield 'sizes '+name,'sizes '+show(bins[i]for i in range(1+max(bins)))
        for code in ['*']+list(range(2+max(bins))):
            A=[z for z in rows if code=='*'or sum(z)==code]
            n=len(A)
            for rank,x in enumerate(A):
                reply=f'page {n} {cost(n)} {rank} {show(x)}'
                yield f'find {code} {show(x)} {name}',reply
                yield f'get {code} {rank} {name}',reply
            yield f'get {code} {n} {name}',f'outside {n} {cost(n)}' if n else'empty'
            yield f'find {code} 1 {name}',f'absent {n} {cost(n)}'

def allocate(bits,sizes,deadline):
    slots=1<<bits
    need_each=[]
    for n,d in zip(sizes,deadline):
        count=1
        while count<n or count*(1<<d)<slots:count*=2
        need_each.append(count)
    if sum(need_each)>slots:return need_each,None
    full=['']*slots
    headers={}
    # Try available aligned blocks in numerical order, largest first.
    for i in sorted(range(len(sizes)),key=lambda i:-need_each[i]):
        n=need_each[i];start=next(j for j in range(0,slots,n) if not any(full[j:j+n]))
        headers[i]=word(start//n,bits-cost(n))
        for j in range(n):full[start+j]=(i,j)
    return need_each,([headers[i]for i in range(len(sizes))],full)
def stop():
    d=numbers(files(54)[0])
    samples=[(s,t)for n in range(1,4)for s in product(range(1,4),repeat=n)for t in product(range(4),repeat=n)]
    samples.append((d['sizes'],d['deadlines']))
    for sizes,t in samples:
        cut=max(cost(a)+b for a,b in zip(sizes,t))
        least=next((b for b in range(cut+1) if allocate(b,sizes,t)[1] is not None),'never')
        for b in range(8 if len(sizes)>3 else 6):
            key=f'{b} {show(sizes)} {show(t)}'
            needs,layout=allocate(b,sizes,t)
            bill=f'{sum(needs)} {1<<b} {cut} {least}'
            yield 'plan '+key,('over '+bill if not layout else f'fit {bill} '+show(layout[0]))
            if len(sizes)<=3:continue
            for i,n in enumerate(sizes):
                for j in range(n+1):
                    ans='unavailable'
                    if layout:
                        hdr,allwords=layout
                        ans='absent' if j==n else f'packet {hdr[i]} {word(j,cost(needs[i]))} {word(allwords.index((i,j)),b)}'
                    yield f'write {key} {i} {j}',ans
            for k in range(b+1):
                for prefix in range(1<<k):
                    ans='unavailable'
                    if layout:
                        hdr,allwords=layout
                        slots=[r for z,r in enumerate(allwords) if z>>(b-k)==prefix]
                        groups={v[0]if v else None for v in slots}
                        if not any(slots):ans='unassigned'
                        elif len(groups)>1:ans='wait'
                        else:
                            i,j=slots[0];length=b-cost(needs[i])
                            ans=f'total {i} {length}'if k<b else ('ledger'if j<sizes[i] else'unused')+f' {i} {length} {j}'
                    yield f'read {key} {word(prefix,k)}',ans
@lru_cache(None)
def arrangement(n,slots):
    # Directly partition n pages into nonempty blocks. Maximize indistinguishable pairs.
    def blocks(x,c):
        if x==0:yield ();return
        for y in range(1,min(c,x)+1):
            for tail in blocks(x-y,y):yield (y,)+tail
    options=list(blocks(n,slots))
    return min(len(g)for g in options),min(sum(x*y for x,y in combinations(g,2))for g in options)
def charge(b,k,c):
    opts=[arrangement(x,1<<(b-k))for x in c]
    occupied=sum(x for x,y in opts)
    if occupied>1<<k:return f'over {occupied} {1<<k}'
    lost=[y for x,y in opts]
    return f'fit {occupied} {sum(lost)} {sum(v*(v-1)//2 for v in c)} {show(lost)}'
def inspect(b,k,groups):
    allwords=[w for group in groups for w in group]
    if len(set(allwords))!=len(allwords):return 'duplicate'
    heads=[{w[:k]for w in g}for g in groups]
    if any(a&b for a,b in combinations(heads,2)):return 'mixed'
    loss=[sum(x[:k]!=y[:k]for x,y in combinations(g,2)) for g in groups]
    return f'audit {sum(map(len,heads))} {sum(loss)} {show(loss)} '+charge(b,k,list(map(len,groups)))
def read_more():
    for b in range(6):
        for k in range(b+1):
            for n in range(1,4):
                for c in product(range(1,6),repeat=n):
                    yield f'price {b} {k} {show(c)}',charge(b,k,c)
    words=[r[1:]for r in read(files(55)[0])if r[0]=='words']
    for k in range(7):
        yield f'price 6 {k} 1,4,10,12,8',charge(6,k,[1,4,10,12,8])
        yield f'read 6 {k} ' +';'.join(map(show,words)),inspect(6,k,words)
    for assignment in product(range(3),repeat=4):
        g=[[word(i,2)for i,x in enumerate(assignment)if x==v] for v in (1,2)]
        if not all(g):continue
        for k in range(3):yield f'read 2 {k} '+';'.join(map(show,g)),inspect(2,k,g)
    yield 'read 3 2 010;101,010','duplicate'

@lru_cache(None)
def setups(n):
    if n==0:return [()]
    return [(j,)+q for j in range(2,n+1)for q in setups(n-j)]
def manual():
    directory={}
    for k in range(4,11):
        allsites=setups(2*k+1);allowed=[s for s in allsites if sum(v%2 for v in s)>=3]
        names=sorted({tuple(sorted(r))for r in allowed})
        directory[k]=names
        yield f'count {k}',f'counts {len(allowed)} {len(names)} {cost(len(names))}'
        for i,s in enumerate(names):yield f'manual {k} {i}',f'manual {i} {show(s)}'
        yield f'manual {k} {len(names)}','outside'
        for site in allsites:
            s=tuple(sorted(site));idx=names.index(s) if s in names else None
            yield f'site {k} {show(site)}',f'manual {idx} {show(s)}' if idx is not None else'one-odd'
    for f in files(56):
        d=numbers(f);k=d['allowance'][0];a=d['site-a'];b=d['site-b'];names=directory[k]
        x,y=tuple(sorted(a)),tuple(sorted(b))
        if x not in names or y not in names:ans='one-odd'
        elif x==y:
            # Label each drawer by length, which copy of that chain, and its local position.
            def address(seq):return [(l,seq[:i].count(l),j)for i,l in enumerate(seq)for j in range(l)]
            old=address(b)
            ans=f'same {names.index(x)} '+show(old.index(key)+1 for key in address(a))
        else:
            u=next(j for j in sorted(set(x+y))if x.count(j)!=y.count(j))
            ans=f'different {names.index(x)} {names.index(y)} {u} {x.count(u)} {y.count(u)}'
        yield f'compare {k} {show(a)} {show(b)}',ans
def malformed(b):
    for x in ['', 'unknown',*{
        51:['audit 2 0','audit 1 0,01','audit 1 0,1,0'],
        52:['audit 1 1 0,1','audit 01 1 0,1,0','audit 5 3 0,0,0,3'],
        53:['sizes -','find 0 2 129','sizes 10,01'],
        54:['plan 85 1 1','read 2 1 1 000','plan 2 1,0 1,1'],
        55:['price 3 4 1','read 1 1 1;2','price 6 2 1,0,7'],
        56:['count 2','manual 6 -1','site 5 1,10']}[b]]:
        yield x,'invalid'
def main(b):
    table=list([before,second,catalog,stop,read_more,manual][b-51]())+list(malformed(b))
    req,ans=map(list,zip(*table,strict=True))
    need(len(set(req))==len(req),Counter(req).most_common(1))
    probe={51:'audit 76,72,44 55,63,45,29',52:'audit 6 7,2,6,2,6 1,4,6,3,4,4,1',53:'get 2 9 4,2,3,2,4',
        54:'write 6 1,4,10,12,8 3,3,3,3,3 2 9',55:'price 6 3 1,4,10,12,8',56:'compare 5 3,3,3,2 2,3,3,3'}[b]
    idx=req.index(probe)
    digest=hashlib.sha256();visit(digest,req,ans)
    with TemporaryDirectory()as tmp:
        for level in (0,3):check(build(tmp,src(b),level),req,ans,idx)
    emit(dict(b=b,folder=dirs[b],requests=len(req),invalid=ans.count('invalid'),digest=digest.hexdigest(),
       control=dict(index=idx+1,request=probe,answer=ans[idx]),orders=['forward','reverse'],levels=[0,3],
       source={p.name:sha(p)for p in [src(b),here/'counts.py',here/'transport.py',desk/'quiet-line/compare.py',
             desk/'one-step-away/readers.py',*files(b)]}),'rows'+str(b)+'.json')
if __name__=='__main__':main(int(sys.argv[1]))
