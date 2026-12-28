"""Local cross-checks for the nine review-order readers. Quote names use one-based IDs on the wire."""
from transport import here,desk,build,check,need,emit,visit,sha,hashlib,TemporaryDirectory,sys
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
import csv,math
dirs=dict(enumerate('in-time how-many-orders missing-factors log-without-order-r2 every-pair one-of-these too-many-rules same-score one-line-twice'.split(),36))
sources=dict(enumerate('clock route choices summary pairs groups book compare copies'.split(),36))
def src(b):return desk/dirs[b]/'rust'/(sources[b]+'.rs')
def files(b):return sorted((desk/dirs[b]).glob('*.tsv'))
def row(xs):return ' '.join(map(str,xs))
def csvs(xs):return ','.join(map(str,xs))or'-'
def label(ids):return csvs(i+1 for i in ids)
def word(n,x):return ''.join(str(x>>i&1)for i in range(n))or'-'
def bits(group):return sum(1<<i for i in set(group))
def powerset(xs):
    for k in range(len(xs)+1):yield from combinations(xs,k)
def flags(t,a):return row(word(t,x)for x in a)
def read(b,file='visible.tsv'):
    with (desk/dirs[b]/file).open(encoding='utf8')as f:
        table=list(csv.reader(f,delimiter='\t'))
    return len(table)-1,tuple(bits(i for i,r in enumerate(table[1:])if r[j]!=r[1]) for j in range(2,len(table[0])))
def candidates(t,k,a):
    # Explicitly compare the full answer set before and after each deletion.
    return {v:frozenset(i for i,d in enumerate(a)if not d&v)for v in range(1<<t)if v.bit_count()<=k}
def trace(book,seq):
    live=set(seq);out=[]
    for i in seq:
        before=[key for key,vals in book.items()if live&vals]
        after=[key for key,vals in book.items()if (live-{i})&vals]
        if before==after:
            live.remove(i);out.append(i)
    return tuple(sorted(live)),tuple(out)
def tables(b):
    for t in range(3):
        for k in range(t+1):
            for a in product(range(1<<t),repeat=3):yield t,k,a
    t,a=read(b)
    for k in (1,2):yield t,k,a
def clock():
    for t,k,a in tables(36):
        book=candidates(t,k,a);cards=[v for v in book if v.bit_count()==k]
        def matches(i,c):return book[cards[c-1]&~a[i]]
        for seq in permutations(range(len(a))):
            prefix=[t,k,label(seq)]
            keep,_=trace(book,seq)
            before=set(seq);why=[0]*len(a)
            for i in seq:
                if i not in keep:before.remove(i);continue
                why[i]=next(c for c in range(1,len(cards)+1)if before&matches(i,c)=={i})
            yield row(['issue',*prefix,flags(t,a)]),csvs(why)
            ask=['*' if x else 0 for x in why]
            yield row(['audit',*prefix,csvs(ask),flags(t,a)]),'ok '+csvs(why)
            # Try changing a retained reason while holding the actual ending fixed.
            for i in keep:
                for b in range(1,len(cards)+1):
                    if b==why[i]:continue
                    alt=why[:];alt[i]=b
                    shared=(matches(i,b)&set(keep))-{i}
                    late=matches(i,b)&set(seq[seq.index(i)+1:])
                    if shared:ref=f'shared {i+1} {min(shared)+1} | '+csvs(why)
                    elif late:ref=f'late {i+1} {min(late)+1} | '+csvs(why)
                    else:ref='ok '+csvs(alt)
                    yield row(['audit',*prefix,csvs(alt),flags(t,a)]),ref
def census(b):
    for t,k,a in tables(b):
        book=candidates(t,k,a)
        full=tuple(range(len(a)))
        orders=list(permutations(full))
        fixed=defaultdict(list);by_set=defaultdict(list)
        for w in orders:
            keep,log=trace(book,w);fixed[log].append(w);by_set[keep].append(w)
        def removable(live):
            return tuple(i for i in full if i in live and all((live-{i})&r for r in book.values() if r))
        for keep in powerset(full):
            removed=tuple(i for i in full if i not in keep)
            Y=set(keep)
            good=by_set[keep]
            err=next((f'lost {v}'for v,r in book.items() if r and not r&Y),None)
            if not err:
                err=next((f'extra {i+1}'for i in keep if i in removable(Y)),None)
            need(bool(err)!=bool(good),'terminal test')
            problem=[t,k,label(keep)]
            tail=flags(t,a)
            if b in (37,38):
                for log in permutations(removed):
                    cmd=[t,k,label(log)]
                    if err:
                        yield row(['count',*cmd,tail]),err
                        continue
                    histories=fixed[log]
                    need(histories,'log impossible')
                    if b==37:
                        stats=[]
                        for i in keep:
                            wait=min(sum(w.index(j)<w.index(i)for j in log)for w in histories)
                            live=set(full)-set(log[:wait])
                            v=min((v for v,r in book.items()if r&live=={i}),key=lambda v:(v.bit_count(),v))
                            stats.append((i,wait,v))
                        stats.sort(key=lambda v:(-v[1],v[0]))
                        yield row(['count',*cmd,tail]),row(['ok',len(histories),*(f'{i+1}:{wait}:{v}'for i,wait,v in stats)])
                    else:
                        masks=[removable(set(full)-set(log[:p]))for p in range(len(log))]
                        fs=list(map(len,masks))
                        missing=[n for n in range(1,len(a)+1)if n not in fs]
                        answer=row(['ok',len(histories),csvs(fs),csvs(missing),csvs(map(bits,masks))])
                        yield row(['count',*cmd,tail]),answer
                        for p in range(len(log)-1):
                            swap=log[:p]+(log[p+1],log[p])+log[p+2:]
                            now=removable(set(full)-set(swap[:p+1]))
                            yield row(['swap',*cmd,p+1,tail]),answer+f' | {fs[p+1]} {len(now)} {bits(now)} {len(fixed[swap])}'
            elif b==39:
                q=row(['count',*problem,tail])
                if err:yield q,err;continue
                cnt=Counter(w[0]for w in good)
                ready=bits(i for i in keep if cnt[i])
                yield q,f'ok {len(good)} {1<<len(removed)} {ready} | '+csvs(cnt[i]for i in full)
                for p,w in enumerate(good):
                    yield row(['pick',*problem,p,tail]),label(w)
                    yield row(['locate',*problem,label(w),tail]),str(p)
                yield row(['pick',*problem,len(good),tail]),'outside'
            elif b==40:
                # Learn necessary pairs by intersecting *actual* successful histories.
                if err:yield row(['pairs',*problem,tail]),err;continue
                comp={i:{j for j in removed if all(w.index(j)<w.index(i) for w in good)} for i in keep}
                tests={i:[(r-Y,v)for v,r in book.items()if r&Y=={i}]for i in keep}
                desc=[];gaps=[]
                for i in keep:
                    vals=[v for r,v in tests[i] if r<=comp[i]]
                    value=min(vals,key=lambda v:(v.bit_count(),v))if vals else '-'
                    if not vals:gaps.append(i)
                    desc.append(f'{i+1}:{bits(comp[i])}:{value}')
                if gaps:
                    i=gaps[0]
                    seq=sorted(comp[i])+[i]+sorted(set(removed)-comp[i])+sorted(Y-{i})
                    need(tuple(seq) not in good,'false pass missing')
                    header=f'gap {i+1} '+label(seq)
                else:header='exact'
                yield row(['pairs',*problem,tail]),header+' | '+row(desc)
                for w in orders:
                    before=set();answer='works'
                    for i in w:
                        if i in keep:
                            if comp[i]-before:
                                answer=f'pair {1+min(comp[i]-before)} {i+1}';break
                            if answer=='works' and not any(r<=before for r,v in tests[i]):answer=f'choice {i+1}'
                        before.add(i)
                    need((answer=='works')==(w in good),'different qualified outcome')
                    yield row(['order',*problem,label(w),tail]),answer
            elif b==41:
                q=row(['groups',*problem,tail])
                if err:yield q,err;continue
                # A group is required when every successful permutation places at
                # least one of its members before the corresponding survivor.
                rules=[]
                for i in keep:
                    small=[]
                    for g in powerset(removed):
                        if any(set(h)<=set(g)for h in small):continue
                        if all(any(w.index(j)<w.index(i) for j in g) for w in good):
                            small.append(g);rules.append((i,g))
                need(all((w in good)==all(any(w.index(j)<w.index(i)for j in g)for i,g in rules)for w in orders),'gate')
                size=max([0]+[len(g)for _,g in rules])
                yield q,row(['ok',size,'|',*(f'{i+1}:'+label(g)for i,g in rules)])

def checklist():
    # Enumerate every candidate page and every order literally for small books.
    for t,k in [(0,0),(2,1),(3,1),(3,2)]:
        q=math.comb(t,k)
        ownerlists=[o for m in range(5)for o in product(range(q),repeat=m)]
        if (t,k)==(3,1):
            t0,a=read(42)
            need(t0==t and a[0]==0,'broad position')
            ownerlists.append(tuple(next(i for i in range(t)if not x>>i&1)for x in a[1:]))
        for owners in ownerlists:
            n=len(owners)+1;prefix=[t,k,label(owners)]
            blocks=[[j+1 for j,g in enumerate(owners)if g==i]for i in range(q)]
            pages=list(product(*blocks))
            for h,line in enumerate(pages):
                cert=[j for j in range(1,n)if j not in line]+[0]+sorted(line)
                need([p for p in pages if all(j in line for j in p)]==[line],'not isolated')
                yield row(['page',*prefix,h]),f'members {label(line)} only {label(cert)}'
                yield row(['rank',*prefix,label(line)]),'global '+str(h)
            for order in permutations(range(n)):
                pending=set(order[order.index(0)+1:])
                late=[h for h,line in enumerate(pages)if set(line)<=pending]
                if late:result=f'first {late[0]} '+label(pages[late[0]])
                else:result='clear '+str(next(i+1 for i,x in enumerate(blocks)if not set(x)&pending))
                yield row(['review',*prefix,label(order)]),f'total {len(pages)} missed {len(late)} {result}'
                for i,h in enumerate(late):
                    yield row(['missed',*prefix,label(order),i]),f'global {h} members {label(pages[h])}'

def rival_rows(t,k,rows):
    return [frozenset(i for i,r in enumerate(rows) if not r&s)for s in range(1<<t)if s.bit_count()==min(k,t)]
def win(groups,early):
    return next((j+1 for j,g in enumerate(groups) if g<=early),0)
def compare():
    def transfer(group,other,m):
        alt=[win(other,s) for s in group]
        if 0 not in alt:return 'keeps '+csvs(alt)
        j=alt.index(0);s=group[j]
        cert=[x+1 for x in sorted(s)]+[0]+[x+1 for x in range(m)if x not in s]
        return f'switch {j+1} {bits(s)} '+label(cert)
    t,a=read(43,'blue.tsv');u,b=read(43,'gold.tsv')
    need(a[0]==b[0]==0,'wrong broad position')
    examples=[(t,1,u,1,a[1:],b[1:])]
    examples.extend((2,k,2,l,x,y)for x,y in product(product(range(4),repeat=2),repeat=2)for k,l in product(range(3),repeat=2))
    for t,k,u,l,x,y in examples:
        m=len(x);args=[t,k,u,l,m,flags(t,x),flags(u,y)]
        gx,gy=rival_rows(t,k,x),rival_rows(u,l,y)
        totals=[0]*4;counts=[[0]*4 for _ in range(m+1)]
        for order in permutations(range(m+1)):
            place=order.index(0);early={v-1 for v in order[:place]}
            i,j=win(gx,early),win(gy,early)
            ix=int(i>0)+2*int(j>0)
            totals[ix]+=1;counts[place][ix]+=1
            yield row(['order',*args,label(order)]),f'set {bits(early)} blue {i} gold {j}'
        answer=' | '.join([csvs(totals),row(csvs(c)for c in counts),transfer(gx,gy,m),transfer(gy,gx,m)])
        yield row(['compare',*args]),answer

def copies():
    cases=[(m,groups)for m in range(4)for n in range(4)for groups in product(range(1<<m),repeat=n)]
    for title in ['blue.tsv','gold.tsv']:
        t,a=read(44,title);need(a[0]==0,'first quote')
        cases.append((len(a)-1,tuple(map(bits,rival_rows(t,1,a[1:])))))
    for m,groups in cases:
        options=[tuple(j for j in range(m) if s>>j&1) for s in groups]
        pages=list(product(*options))
        counts=Counter(bits(p)for p in pages)
        small=sorted(s for s in counts if not any(v!=s and v&s==v for v in counts))
        arg=[m,*groups]
        yield row(['list',*arg]),row(f'{s}:{counts[s]}'for s in small)or'-'
        for i,values in enumerate(pages):
            raw=bits(values)
            remaining=raw
            for j in range(m):
                alt=remaining&~(1<<j)
                if any(v&alt==v for v in small):remaining=alt
            first=next(q for q,y in enumerate(pages)if bits(y)==remaining)
            out=f'id {i} names {label(values)} raw {raw} minimal {remaining} first {first} copies {counts[remaining]}'
            yield row(['trace',m,i,*groups]),out
            if raw==remaining:
                j=sum(bits(y)==raw for y in pages[:i])
                yield row(['copies',m,raw,j,*groups]),out
def invalid(b):
    samples={
      36:['issue 1 1 2 0','audit 1 1 1 9 1','issue 2 2 1,1 01 10'],
      37:['count 1 0 2 0','count 1 0 1,1 1','count 18 0 -'],
      38:['swap 1 1 1 1 0','swap 2 1 1,2 0 00 11','count 0 0 0 -'],
      39:['count 1 1 0 0','count 3 2 1,1 011 100','count 18 0 -'],
      40:['pairs 1 1 0 1','order 1 0 1 2 1','pairs 1 1 1 2'],
      41:['groups 3 2 1,1 100 010','inspect 1 1 1 1 1 0','groups 0 0 2 -'],
      42:['review 2 1 1 2,2','page 1 1 1 1','rank 2 2 1 1'],
      43:['compare 2 1 2 1 2 11 10','order 1 1 1 1 1 1 1 1,1','compare 18 1 2 0 0'],
      44:['list 1 2','trace 3 1 0','copies 3 2 0 1']}
    for r in ['', 'unknown 2 1 1',*samples[b]]:yield r,'invalid'
def run(b):
    entries=clock()if b==36 else census(b)if b<42 else checklist()if b==42 else compare()if b==43 else copies()
    items=list(entries)+list(invalid(b))
    req,ans=map(list,zip(*items,strict=True))
    need(len(set(req))==len(req),Counter(req).most_common(1))
    probes={36:'audit 3 2 1,2,3 1,1,0',37:'count 4 1 4,5 ',38:'swap 4 1 4,5 1 ',39:'count 4 1 1,2,3 ',
        40:'order 4 1 3,4 1,3,4,2,5 ',41:'groups 4 1 3,4 ',42:'review 3 1 1,2,3,1,2,3 3,1,2,4,5,6,7',43:'compare 4 1 4 1 5 ',44:'trace 5 29 '}
    pos=next(i for i,x in enumerate(req)if x.startswith(probes[b]))
    digest=hashlib.sha256();visit(digest,req,ans)
    with TemporaryDirectory()as tmp:
        for level in (0,3):
            check(build(tmp,src(b),level),req,ans,pos)
    r=dict(b=b,folder=dirs[b],requests=len(req),invalid=ans.count('invalid'),digest=digest.hexdigest(),
        control=dict(index=pos+1,request=req[pos],answer=ans[pos]),levels=[0,3],orders=['forward','reverse'],
        source={p.name:sha(p) for p in [src(b),here/'timing.py',here/'transport.py',desk/'quiet-line/compare.py',desk/'one-step-away/readers.py',*files(b)]})
    emit(r,'rows'+str(b)+'.json')
if __name__=='__main__':run(int(sys.argv[1]))
