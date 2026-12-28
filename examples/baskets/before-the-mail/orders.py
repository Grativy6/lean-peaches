"""Explicit price words, every typo pair and observed question. No reader is executed here."""
from itertools import product,combinations
from collections import Counter,defaultdict
from functools import lru_cache
def need(test,msg):
    if not test:raise ValueError(msg)
def strings(n):return [''.join(s)for s in product('01',repeat=n)]
def distance(x,y):return sum(a!=b for a,b in zip(x,y,strict=True))
def stamp(s):return s+str(sum(int(s[-k]) for k in (3,5,6))%2)
def names(group):return ''.join('ABCDEFGH'[i] for i in group)or'-'
def show(xs):return ','.join(map(str,xs))
def flip(s,ids):return ''.join(str(int(v)^int(i in ids))for i,v in enumerate(s))
def orders():
    # Enumerate subsets to which the clerk gave the extra 14 units.
    data=[]
    for k in range(8):
        for paid in combinations(range(1,8),k):
            if sum(paid)==14:data.append(''.join(str(int(v in paid))for v in range(7,0,-1)))
    return sorted(data)
base=orders();full=list(map(stamp,base))
need(len(set(base))==8,'order inventory')
ids='ABCDEFGH';labels='7654321K'
positions=sorted(combinations(range(8),2),key=lambda e:((7-e[0])^(7-e[1]),e[0]))
pairs=[''.join(labels[j]for j in e)for e in positions]
events=[[flip(x,e) for e in positions]for x in full]
source=defaultdict(list)
for i,row in enumerate(events):
    for word in row:source[word].append(i)
need(len(source)==112 and pairs[0]=='76','events')

def compulsory(table,cost):
    # Enumerate actual corruptions. Keep the specified layer even if a particular deletion
    # doesn't lower the minimum distance.
    results=[]
    for i,row in enumerate(table):
        results.append(sum(any(y!=i and distance(flip(row,ids),s)<=1 for y,s in enumerate(table))
            for ids in combinations(range(len(row)),cost)))
    return results
def erase(rows):
    d=min(distance(x,y)for x,y in combinations(rows,2))
    if d<4:return 'distance'
    plain=compulsory(rows,d-1)
    deletions=[compulsory([x[:j]+x[j+1:]for x in rows],d-2)for j in range(len(rows[0]))]
    return ' '.join([str(d),show(plain),*map(show,zip(*deletions,strict=True))])
def words63():
    data=[];extra={};possible=[]
    for mode in ('plain','after','before'):
        transfer=full if mode=='before'else base
        catalog=base if mode=='plain'else full
        totals=[[[0,0,0]for _ in range(len(s)+1)]for s in transfer]
        for w in strings(len(transfer[0])):
            received=stamp(w)if mode=='after'else w
            raw=[distance(w,s)for s in transfer]
            compared=[distance(received,s)for s in catalog]
            answer=next((i+1 for i,c in enumerate(compared)if c<=1),0)
            data.append((f'read {mode} {w}',f'{answer} {received} '+''.join(map(str,raw))+' '+''.join(map(str,compared))))
            for i,c in enumerate(raw):totals[i][c][0 if answer==i+1 else 1 if not answer else 2]+=1
        for x,T in zip(ids,totals,strict=True):data.append((f'walk {mode} {x}',' '.join(map(show,T))))
        extra[mode]=totals
    edges=[(i,j)for i,j in combinations(range(8),2)if distance(base[i],base[j])==3]
    for assignment in strings(8):
        same=sum(assignment[i]==assignment[j]for i,j in edges)
        # Each unseparated edge is directed both ways with three different remaining bits.
        data.append(('extend '+assignment,f'{3 if same else 4} {6*same}'))
        if not same:possible.append(assignment)
    for size in (2,3,4,8):
        for subset in combinations(full,size):data.append(('drops '+show(subset),erase(subset)))
    data.append(('drops '+show(base),'distance'))
    bad=[('walk before I','row'),('extend 012','syntax'),('read early 0000000','mode'),('drops 10,01','size'),('','syntax')]
    extra['working']=possible
    return data+bad,bad,extra,next(i for i,(r,_)in enumerate(data)if r=='read plain 0110110')
def ask(i,q):return '-'if q=='-'else ''.join(base[i][-int(k)]for k in q)
def fits(p,q):return len(set(ask(i,q)for i in p))==len(p)
def choices(p):
    return next(q for q in queries if fits(p,q))
queries=['-']+[''.join(x)for n in (1,2)for x in combinations('1234567',n)]
def words64():
    cases=[];tally=Counter()
    tags=[''.join(str(int(a!=b))for a,b in zip(s,s[1:]))for s in (ask(i,'124')for i in range(8))]
    for w in strings(8):
        group=source.get(w)or [i for i,s in enumerate(full) if distance(w,s)<2]
        q=choices(group)
        if not group:ans='outside - - - -';status='outside'
        else:
            cost=distance(w,full[group[0]])
            status='clean'if cost==0 else'repair'if cost==1 else'single'if len(group)==1 else'ask'
            ans=' '.join((status,names(group),q,show(ask(i,q)for i in group),''.join(str(int(tags[i],2))for i in group)))
        cases.append(('read '+w,ans));tally[status]+=1
        for panel in queries:
            for reply in (['-']if panel=='-'else strings(len(panel))):
                hit=[i for i in group if ask(i,panel)==reply]
                cases.append((f'lookup {w} {panel} {reply}',names(hit)))
    for mask in strings(7):
        q=''.join(str(i+1)for i,x in enumerate(mask)if x=='1')or'-'
        cases.append(('score '+q,str(sum(fits(g,q)for g in source.values()))))
    # Every assignment of four labels. Collapse the equalities only after recording each answer.
    groups=Counter(tuple(p)for p in source.values()if len(p)>1)
    paid=sum(len(p)==1 for p in source.values())
    best=0
    for digits in product('0123',repeat=8):
        score=paid+sum(k for p,k in groups.items()if len({digits[i]for i in p})==len(p))
        cases.append(('code '+''.join(digits),str(score)))
        best+=score==112
    bad=[('code 44444444','labels'),('lookup 00000000 11 10','query'),('score 71K','query'),
         ('lookup 11000010 2 02','answer'),('read','syntax')]
    tag=''.join(str(int(x,2))for x in tags)
    return cases+bad,bad,dict(surfaces=tally,tag=tag,fourColorings=best),cases.index(('code '+tag,'112'))

short=['-','1','2','4','12','47']
wide=['12','14','124']
best=['-','1','2','4','12','17','27']
# Frozen choice of panel is a shared part of the instrument. Check costs and disclosures separately.
three={'12':'ABC ABD ACD BCD EFG EFH EGH FGH'.split(),
       '17':'ABE ACE ACG AEG BDF BDH BFH CEG DFH DGH'.split(),
       '27':'ABF ADF ADG AEF AFG BCE BCH BEF BEH CDG CDH CEH CGH DFG'.split()}
@lru_cache(None)
def policy(w):
    people=source[w];tag=names(people)
    if len(people)==1:q='-'
    elif len(people)==2:q=next(k for k,prev in zip('124','412')if fits(people,k) and not fits(people,prev))
    else:q=next(x for x in ['12','47']if fits(people,x))
    axes=[j for j,x in zip(range(7,-1,-1),w,strict=True)if x=='1']
    g=next(g for g in range(1,8)if sum((i&1)for i in axes)%2==g&1 and
               sum((i>>1)&1 for i in axes)%2==(g>>1)&1 and sum(i>>2 for i in axes)%2==g>>2)
    fixed={1:'124',2:'124',3:'14',4:'124',5:'12',6:'12',7:'124'}[g]
    opt=q
    if len(people)==3:opt=next(u for u,L in three.items()if tag in L)
    if len(people)==1 and (w==events[0][1] or w==events[7][1]):opt='27'
    need(all(fits(people,x)for x in (q,fixed,opt)),('aliased panel',w))
    return (g,tag,q,fixed,opt)

def charge(q):return 0 if q=='-'else len(q)
def totals(row,weights,slot,panels):
    ans=Counter()
    for w,k in zip(row,weights,strict=True):ans[policy(w)[slot]]+=k
    return [ans[k]for k in panels],sum(charge(k)*n for k,n in ans.items())

def byweight(weights):
    hist,bill=zip(*(totals(row,weights,2,short)for row in events),strict=True)
    other=[totals(row,weights,3,wide)for row in events]
    need(all(r==other[0]for r in other),'visible fixed requests')
    mass,cost=other[0]
    return ' '.join([str(sum(weights)),str(cost),'same'if len(set(map(tuple,hist)))==1 else'different',
                     show(mass),show(bill),*map(show,hist)])
def words65_66(b):
    cases=[];bias=[2]+[1]*27;counts={}
    for w in strings(8):
        if w in source:
            g,s,q,fix,opt=policy(w)
            a=f'{g} {s} {q} {fix}'if b==65 else f'{s} {q} {opt}'
        else:a='outside'
        cases.append(('read '+w,a))
    for i,x in enumerate(ids):
        for j,pair in enumerate(pairs):
            w=events[i][j];g,s,q,fix,opt=policy(w)
            z=fix if b==65 else opt
            cases.append((f'event {pair} {x}',f'{j} {w} {g if b==65 else bias[j]} {s} {q} {ask(i,q)} {z} {ask(i,z)}'))
        if b==66:
            obs,wt=totals(events[i],bias,4,best)
            _,v=totals(events[i],[1]*28,4,best)
            cases.append(('bill '+x,f'{v} {wt} {show(obs)}'))
            counts[x]=[v,wt,obs]
    if b==65:
        tests=[[1]*28,[2**60+2**i for i in range(28)]]
        for k in range(1,4):
            for C in combinations(range(28),k):
                tests.append([1+int(i in C)for i in range(28)])
        tests.extend([[int(j==i)for j in range(28)]for i in range(28)])
        for weights in tests:
            r=byweight(weights)
            cases.append(('weigh '+show(weights),r))
            if weights in (bias,[1]*28):counts[show(weights)]=r
        counts['profiles']=len(tests)
        counts['invariant']=sum(' same ' in v for q,v in cases if q.startswith('weigh '))
    bad=[('read 0000','syntax'),('event 67 A','pair'),('event 76 I','order'),('','syntax')]
    bad.append(('weigh 0,0','count')if b==65 else('bill I','order'))
    return cases+bad,bad,counts,next(i for i,(q,_)in enumerate(cases)if q=='event 76 A')
def cases(b):
    return {63:words63,64:words64}.get(b,lambda:words65_66(b))()
