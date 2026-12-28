"""Fresh finite readings of B45--B50, using complete schedules, subsets and lock assignments."""
from transport import here,desk,build,check,send,need,sha,emit,visit,hashlib,TemporaryDirectory,sys
from collections import Counter
from itertools import product,permutations,combinations
import csv,math
dirs=dict(enumerate('one-rule-short last-line-out show-the-rows locked-copies all-but-six one-more-copy'.split(),45))
sources=dict(enumerate('edits batches rows slots cover rare'.split(),45))
def src(b):return desk/dirs[b]/'rust'/(sources[b]+'.rs')
def extra(b):return [desk/dirs[b]/(n+'.tsv') for n in {45:['blue','gold'],46:['triangle'],47:['review','duplicate','conflict','seventeen'],49:['five','repeat','four'],50:['five','repeat']}.get(b,[])]
def wire(*xs):return ' '.join(map(str,xs))
def show(xs):return ','.join(map(str,xs))or'-'
def mask(group):return sum(1<<i for i in set(group))
def ints(x):return [i for i in range(x.bit_length())if x>>i&1]
def members(m,v):return [i for i in range(m) if v>>i&1]
def sub(x,y):return x&y==x
def minimal(D):
    return sorted(x for x in set(D)if not any(y!=x and sub(y,x)for y in D))
def hit(m,groups):return minimal([s for s in range(1<<m)if all(x&s for x in groups)])
def route(m,u):return show([j+2 for j in range(m)if not u>>j&1]+[1]+[j+2 for j in members(m,u)])
def late(seq):return mask(i-1 for i in seq[seq.index(0)+1:])
def records(p):
    with p.open(encoding='utf8')as f:return list(csv.reader(f,delimiter='\t'))[1:]
def sheets():
    for path in extra(45):
        data=records(path)
        yield len(data[0])-3,tuple(mask(i for i,a in enumerate(r[3:])if a==r[1])for r in data)
def sets(m,k):
    for n in range(k+1):
        for xs in combinations(range(1,1<<m),n):yield xs
def edits():
    for m,groups in [(3,xs)for xs in sets(3,3)]+list(sheets()):
        essential=hit(m,groups)
        schedules=[late(w)for w in permutations(range(m+1))]
        def decision(u,lines):return all(not sub(g,u)for g in lines)
        win={u:decision(u,essential)for u in set(schedules)}
        need(all(y==any(r&u==0 for r in groups)for u,y in win.items()),'review equivalence')
        sx=[]
        for s in essential:
            quantities={}
            for j in [0]+[i+1 for i in ints(s)]:
                replacement=s if j==0 else s^(1<<(j-1))
                changed=[v for v in essential if v!=s]+([replacement]if j else[])
                flips={u for u,y in win.items()if decision(u,changed)!=y}
                quantities[j]=sum(u in flips for u in schedules)
                ext=next((i+1 for i in range(m)if not (replacement>>i&1)and replacement|(1<<i) in flips),0)
                floor=schedules.count(replacement)
                side='refuse'if j else'admit'
                yield wire('price',m,s,j,*groups),wire(side,quantities[j],'floor',floor,'base',replacement,'order',route(m,replacement),'extra',ext)
                if m==5:
                    for u in range(1<<m):
                        yield wire('order',m,s,j,route(m,u),*groups),wire('waiting',u,'before',int(win[u]),'after',int(decision(u,changed)))
            sx.append(f'{s}:{quantities[0]}'+''.join(f',{i+1}={quantities[i+1]}'for i in ints(s)))
        yield wire('all',m,*groups),f'all {len(schedules)} pass {sum(win[u]for u in schedules)} rules {len(sx)} |'+' '.join(sx)
def batches():
    cases=list(sets(3,3))+[tuple(mask(i for i,v in enumerate(r[2:])if v=='1')for r in records(extra(46)[0])),(3,3,1),(0,2,4)]
    for lines in dict.fromkeys(cases):
        failures={u:mask(i for i,v in enumerate(lines)if sub(v,u))for u in range(8)}
        full=[failures[late(w)]for w in permutations(range(4))]
        for drop in range(1<<len(lines)):
            choices=[v for v in full if sub(v,drop)]
            base=choices.count(0);singles=sum(v.bit_count()==1 for v in choices)
            more=[v for v in choices if v.bit_count()>1]
            tags=sorted(minimal(more),key=lambda v:(v.bit_count(),v))
            yield wire('find',3,drop,*lines),wire(*tags)or'-'
            ans=wire('was',base,'singles',singles,'extra',len(more),'now',len(choices))
            if more:
                k=tags[0];u=min((x for x in failures if failures[x]==k),key=lambda x:x.bit_count())
                ans+=' '+wire('first'if k==drop else'contains',k,'waiting',u,'order',route(3,u))
            else:ans+=' additive'
            yield wire('impact',3,drop,*lines),ans
def matrix(m,lines,rows=None):
    if len(lines)<2:return 'few'
    for i,a in enumerate(lines):
        for j,b in enumerate(lines):
            if i!=j and sub(a,b):return wire('redundant',i+1,j+1)
    area=mask(h for x in lines for h in ints(x))
    gaps=[area-x for x in lines]
    for i,j in combinations(range(len(lines)),2):
        if gaps[i]&gaps[j]:return wire('overlap',i+1,j+1,gaps[i]&gaps[j])
    common=mask(i for i in range(m)if all(x>>i&1 for x in lines))
    # Test every subset, retaining exactly the minimal groups hitting all lines.
    needrows=[]
    for s in range(1<<m):
        if s&~area or not all(s&x for x in lines):continue
        if all(any(not ((s^(1<<i))&x)for x in lines)for i in ints(s)):needrows.append(s)
    msg=wire('area',area,'shared',common,'gaps',show(gaps),'floor',math.comb(len(lines),2),'need',len(needrows),'rows',show(needrows))
    if rows is None:return msg
    active=[x&area for x in rows]
    found=[active.index(x)+1 if x in active else 0 for x in needrows]
    bad=[i+1 for i,v in enumerate(active)if not all(v&x for x in lines)]
    missing=[s for s in needrows if s not in active]
    status=('fits','missing','conflict','both')[int(bool(missing))+2*int(bool(bad))]
    return msg+' '+wire(status,'index',show(found),'missing',show(missing),'conflict',show(bad))
def forms():
    for lines in sets(4,3):
        yield wire('plan',4,show(lines)),matrix(4,lines)
        for rs in [(),(0,),(3,5,6),(7,15,12)]:
            yield wire('audit',4,show(lines),*rs),matrix(4,lines,rs)
    for f in extra(47):
        rows=records(f);m=len(rows[0])-2
        def pick(k):return [mask(i for i,v in enumerate(r[2:])if v=='1')for r in rows if r[0]==k]
        d=pick('Line');r=pick('Match')
        yield wire('audit',m,show(d),*r),matrix(m,d,r)

def proposal(k,p,a,old,lock,new):
    if len(new)<len(old):return 'short'
    for i,x in enumerate(new):
        if i<len(old) and x!=old[i] and lock[i]:return wire('lock',i+1)
        if x==0:return wire('bad',i+1)
    missing=set(range(1,k+1))-set(new)
    if missing:return wire('missing',min(missing))
    swaps=sum(x!=y for x,y in zip(old,new))
    fresh=len(new)-len(old)
    return wire('fits'if p>=swaps and a>=fresh else'budget','old',swaps,'new',fresh)
def slotted():
    for k in range(3):
        for n in range(3):
            for old in product(range(k+2),repeat=n):
                for pins in product((False,True),repeat=n):
                    for p,a in [(0,0),(1,0),(1,1)]:
                        locks=''.join('1'if x else'0'for x in pins)or'-'
                        for m in range(n+2):
                            for new in product(range(k+2),repeat=m):
                                yield wire('check',k,p,a,show(old),locks,show(new)),proposal(k,p,a,old,pins,new)
    for lock in ['1100','1000','1101']:
        pin=[v=='1' for v in lock];old=(1,1,2,0)
        for p,a in [(1,1),(2,0),(2,2)]:
            for new in [(1,1,2,3,4),(1,3,2,4),(1,1,2,3),old]:
                yield wire('check',4,p,a,show(old),lock,show(new)),proposal(4,p,a,old,pin,new)
def warning(k,x,lock,p,a):
    todo=set(range(1,k+1))
    held={y for y,l in zip(x,lock,strict=True) if l}
    return (int(0 in held)+2*(len(todo-held)>len(x)-sum(lock)+a)+
            4*(x.count(0)>p)+8*(len(todo-set(x))>p+a))
def population(b):
    for k in range(4):
        for n in range(5):
            yield from ((k,x)for x in product(range(k+2),repeat=n))
    for f in extra(b):
        vals=tuple(int(v) for _,v in records(f))
        if f.stem=='four':need(vals==(0,0,4,4),'four already in exhaustive grid');continue
        yield 4,vals
def values(k,x,usable):
    hit={}
    for lock in product((0,1),repeat=len(x)):
        for p in range(1+len(x)-(sum(lock)if usable else 0)):
            for a in range(k+1):
                z=warning(k,x,lock,p,a)
                if z not in hit or p+a<min(hit[z])+hit[z][min(hit[z])]:hit[z]={}
                if not hit[z]or p+a==min(hit[z])+hit[z][min(hit[z])]:hit[z][p]=a
    need(6 not in hit,'unexpected score')
    return hit
def cover():
    for k,x in population(49):
        for name in ['advertised','usable']:
            choices=values(k,x,name=='usable')
            yield wire('cover',k,name,show(x)),wire('complete' if len(choices)==15 else'partial',*sorted(choices))
def normalize(q,reply):
    if reply=='invalid':return reply
    cmd,k,policy,w=q.split();k=int(k)
    rows=tuple(map(int,w.split(',')))if w!='-'else()
    status,*entries=reply.split();codes=[]
    for s in entries:
        code,edits,adds,pin=s.split(':')
        pins=tuple(map(int,pin)) if pin!='-'else()
        p,a=int(edits),int(adds)
        need(len(rows)==len(pins)and set(pins)<={0,1} and 0<=p<=len(rows)and 0<=a<=k,'invalid witness size')
        need(policy!='usable'or p<=len(rows)-sum(pins),'invalid usable claim')
        need(warning(k,rows,pins,p,a)==int(code),'false alarm witness')
        codes.append(int(code))
    need(len(set(codes))==len(codes),'duplicate alarm')
    return wire(status,*sorted(codes))
def rare():
    for k,x in population(50):
        actual=values(k,x,True)
        def band(n):
            a=actual.get(n,{})
            if not a:return '-'
            need(sorted(a)==list(range(min(a),max(a)+1)),'non-contiguous')
            return f'{min(a)}..{max(a)}'
        cnt=Counter(v for v in x if v in range(1,k+1))
        rare=min(cnt,key=lambda g:(cnt[g],g)) if cnt else None
        item=f'{rare}:{cnt[rare]}' if rare else '-'
        profile=wire('bad',x.count(0),'missing',k-len(cnt),'spare',len(x)-x.count(0)-len(cnt),
                      'rare',item,'two',band(2),'seven',band(7),'nine',int(9 in actual),'full',int(len(actual)==15))
        yield wire('profile',k,show(x)),profile
        if len(x)==5:
            for n,p,a in product((2,7),range(6),range(5)):
                valid=[(i,j)for i,j in actual.get(n,{}).items()if i<=p and j<=a]
                ans='over' if n in actual else 'absent'
                if valid:
                    i,j=min(valid)
                    candidates=[''.join(map(str,l))for l in product((0,1),repeat=5)
                                if sum(l)==len(x)-i and warning(k,x,l,i,j)==n]
                    ans=wire('fits',f'{i}..{max(valid)[0]}','first',i,j,min(candidates))
                yield wire('test',k,n,p,a,show(x)),ans
def invalid(b):
    for q in ['', 'unknown',*{
      45:['all 3 8','price 3 2 1 7','order 1 1 1 2,2 1'],
      46:['impact 1 2 1','find 18 0','impact 2 1 4'],
      47:['audit 18 2,3','plan 1 2','plan 3 1,2 1'],
      48:['check 2 1 2 1 11 1','audit 1 1 1 4 1','check 2 1 1 1 1 4'],
      49:['cover 1 open 0','cover 1 usable 3','cover 0 advertised 02'],
      50:['test 2 6 1 1 1','profile 3 5','profile 00 -']}[b]]:
        yield q,'invalid'
def main(b):
    table=list([edits,batches,forms,slotted,cover,rare][b-45]())+list(invalid(b))
    req,ans=map(list,zip(*table,strict=True))
    need(len(set(req))==len(req),Counter(req).most_common(2))
    idx=next(i for i,r in enumerate(req)if r.startswith({
        45:'price 5 20 0 ',46:'impact 3 7 3 5 6',47:'audit 17 ',48:'check 4 1 1 1,1,2,0 1100 1,1,2,3,4',
        49:'cover 4 usable 0,0,1,5,5',50:'profile 4 0,0,1,1,5'}[b]))
    digest=hashlib.sha256();visit(digest,req,ans)
    wirehash=set()
    with TemporaryDirectory()as tmp:
        for level in (0,3):
            exe=build(tmp,src(b),level)
            if b!=49:check(exe,req,ans,idx);continue
            for rev in (False,True):
                raw=send(exe,req[::-1]if rev else req)
                if rev:raw.reverse()
                act=hashlib.sha256();visit(act,req,raw);wirehash.add(act.hexdigest())
                got=[normalize(q,r)for q,r in zip(req,raw,strict=True)]
                need(got==ans,'changed coverage')
                got[idx]='changed'
                need([i for i,v in enumerate(got)if v!=ans[i]]==[idx],'control')
    need(len(wirehash)<2,'witness drift')
    emit(dict(b=b,folder=dirs[b],requests=len(req),invalid=ans.count('invalid'),wirehash=sorted(wirehash),
       digest=digest.hexdigest(),control=dict(index=idx+1,request=req[idx],answer=ans[idx]),orders=['forward','reverse'],levels=[0,3],
       source={p.name:sha(p)for p in [src(b),here/'changes.py',here/'transport.py',desk/'quiet-line/compare.py',
             desk/'one-step-away/readers.py',*extra(b)]}),'rows'+str(b)+'.json')
if __name__=='__main__':main(int(sys.argv[1]))
