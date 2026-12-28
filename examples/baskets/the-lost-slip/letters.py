"""Reference scenarios for B57–59 and the repair companion. Inputs are synthetic."""
from collections import Counter
from functools import lru_cache
from math import comb,gcd,prod,isqrt
from itertools import combinations_with_replacement
from lostmail import need,encode,parse,shapes,slips,line,show,drops,bill,report,catalog

@lru_cache(None)
def gap(n):
    zeroes=(n+1)//2
    return zeroes,comb(n-zeroes+1,zeroes)
@lru_cache(None)
def events(n):
    # Place nonadjacent zeroes. For a required 1, the left and right intervals are independent.
    z,ways=gap(n)
    varied=[];absent=[]
    for j in range(n):
        a,x=gap(j);b,y=gap(n-j-1)
        if a+b==z:
            if x*y!=ways:varied.append(x*y)
        else:
            need(a+b+1==z,'layer')
            absent.append(x*y)
    return ways,varied,absent
def counts(ns):
    data=[events(n)for n in ns]
    m=prod(d[0]for d in data)
    a=tuple(sorted(v*(m//c)for c,u,_ in data for v in u))
    b=tuple(sorted(v*(m//c)for c,_,w in data for v in w))
    return m,(a,b)
def high(m,v,stock,ns):
    od=tuple(x for x in ns if x%2)
    h=max(v);j=max((x for x in v if x<h),default=0)
    cap=sum(od)+2*(m-1)
    return f'fit {h} {j} {v.count(h)} {v.count(j)} {gcd(*v)} {m} {cap} '+('enough'if stock>=cap else'short')+' '+show(od)
def unbroken(b):
    pairs=[];pools={};tried=set();refused=0
    for ns in shapes(24):
        m,p=counts(ns)
        need(slips(ns)==p,('card-to-count disagreement',ns))
        a,v=p
        if b==57:
            total=sum(ns)
            pairs.append(('make '+show(ns),'read '+encode(p)))
            pairs.append(('read '+encode((a[::-1],v[::-1])),f'manual {m} {total} {total//2} '+show(ns)))
            if len(a)+len(v)<=14:
                for sub in drops(p):
                    if sub==p:continue
                    pairs.append(('read '+encode(sub),'refuse'))
                    refused+=1
        else:
            od=tuple(x for x in ns if x%2)
            need(pools.setdefault(v,(od,m))==(od,m),'peak collision')
            if v in tried:continue
            tried.add(v)
            cap=sum(od)+2*(m-1)
            pairs.append((f'make {m} '+show(od),show(v)))
            for n in (cap-1,cap):
                pairs.append((f'quote {n} '+show(v[::-1]),high(m,v,n,ns)))
    if b==57:
        extra=[('read 2,2 8,8,8,8,8,8','refuse'),('read 0 -','syntax'),('read - 03','syntax'),('make 2,2,3','shape'),('make 1,3,3','shape'),('','syntax')]
        saved=dict(manuals=3830,removed=refused,semanticRefusals=refused+1)
    else:
        extra=[('quote 00 2','syntax'),('quote 1 02','syntax'),('make 4 3,3','shape'),('make 4 3,3,2','shape'),('','syntax')]
        saved=dict(manuals=3830,envelopes=len(pools))
    return pairs+extra,5,saved,1
def heights():
    # Instantiate a longest odd chain plus two length-three chains. Multiplication by any
    # positive scale is possible. Build the achievable pairs instead of asking a root oracle.
    bound=576
    data={}
    for a in range(2,2*isqrt(bound)+1):
        _,(_,v)=counts((3,3,2*a-1))
        h=max(v);j=max((x for x in v if x<h),default=0)
        for m in range(1,bound//h+1):
            item=data.setdefault((h*m,j*m),[0,0])
            item[int(a%2==0)]=m
    result=[];both=[]
    for h,j in sorted(set(data)|{(h,j)for h in range(161)for j in range(161)}):
        d=max(0,h-j)
        c=isqrt(h//d)if d else 0
        f=(isqrt(1+8*(h//d))-1)//2 if d and d%2==0 else 0
        full,half=data.get((h,j),(0,0))
        case='ask'if full and half else'one'if full or half else'none'
        result.append((f'read {h} {j}',f'{case} {d} {c} {f} {full} {half}'))
        if case=='ask':
            both.append([h,j,full,half])
            result.extend([(f'answer {h} {j} yes',f'scale {half}'),(f'answer {h} {j} no',f'scale {full}')])
    result += [('answer 36 35 yes','no-question'),('answer 72 70 perhaps','syntax'),
        ('read 00 1','syntax'),('read 3 -1','syntax'),('read 2','syntax'),('','syntax')]
    return result,5,dict(heights=len(data),ambiguous=both),result.index(('answer 288 280 no','scale 8'))

def edits(p,choices):
    for i,u in enumerate(p):
        def put(t):return p[:i]+(tuple(sorted(t)),)+p[i+1:]
        for x in choices:
            yield put(u+(x,))
            for y in set(u):
                if x!=y:
                    k=u.index(y)
                    yield put(u[:k]+(x,)+u[k+1:])

def tryrepair():
    need(sum(1 for _ in shapes(24))==3830,'catalog size')
    verdicts={};source={}
    def note(row,ns):
        old=source.setdefault(row,ns)
        need(old==ns,('rival manuals',old,ns))
    for ns in shapes(24):
        _,row=counts(ns)
        for child in drops(row):
            if sum(map(len,child))<=23:note(child,ns)
        if sum(map(len,row))<=12:
            for child in edits(row,(*range(1,13),17,42)):note(child,ns)
        elif sum(map(len,row))<23:
            for child in edits(row,[1000000]):note(child,ns)
    for row,ns in source.items():
        change=bill(row,slips(ns))
        act=' '.join(map(str,change[0]))if change else'clean'
        verdicts[row]='candidate '+show(ns)+' '+act
    known=len(verdicts)
    # Unconstrained small packets exercise both refusal and accidental bridges.
    for k in range(11):
        for i in range(min(k,3)+1):
            for a in combinations_with_replacement(range(1,4),i):
                for v in combinations_with_replacement(range(2,6),k-i):
                    verdicts.setdefault((a,v),None)
    entries=[];tally=Counter()
    for pair,want in sorted(verdicts.items()):
        got=line(pair)
        if want is not None:need(got==want,('known damage',pair,want,got))
        key='none'if got=='none'else got.split()[2]
        tally[key]+=1
        entries.append((encode(pair),got))
    for p in [((1,),(4,)*6),((1,1),(4,)*6),((),(2,)*4+(3,)*2),((),(2,)*5+(3,)),((),(2,)*4+(3,3,4))]:
        entries.append((encode((p[0][::-1],p[1][::-1])),line(p)))
    extra=[('','syntax'),('- 0','syntax'),('- 02','syntax'),('1, -','syntax'),('- 1000001','outside'),
           ('- '+show([2]*24),'outside'),('1 2 3','syntax'),('0,1 4','syntax')]
    probe=entries.index(('- 2,2,2,2,2,3','candidate 3,3,3 B 3 2'))
    return entries+extra,len(extra),dict(known=known,manuals=3830,classified=tally,
        additionalReordered=5,midpoint=report(parse('- 2,2,2,2,2,3'),2)),probe
def cases(b):
    if b==0:return tryrepair()
    if b in (57,58):return unbroken(b)
    if b==59:return heights()
    raise ValueError(b)
