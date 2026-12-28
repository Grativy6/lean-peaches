"""Check the new Rust reader with a Python oracle that only sees complete policies."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from functools import lru_cache
from collections import Counter
import hashlib,json,subprocess,sys
from compare import need,send,build,desk,here,dirs,isolate,pack,join,visit,sha
sys.path.insert(0,str(desk/'missing-row'))
import check as earlier
need(earlier.ROOT==desk/'missing-row','import')
def note(l):return ' '.join(f'{x}={a}'for x,a in l)
def query(n,s,p,q,l,m=None):
    ws=[('pair'if m is not None else'hold'),str(n),str(s),str(p),str(q)]
    if l:ws.append(note(l))
    if m is not None:
        ws.append('|')
        if m:ws.append(note(m))
    return ' '.join(ws)

def indices(n):return range(1<<n)
@lru_cache(None)
def subs(s):return tuple(i for i in range(s+1)if i|s==s)
def nondecreasing(row):
    return all(row[x]<=row[s] for s in range(len(row)) for x in subs(s))
@lru_cache(None)
def paired(a,b):
    # For each true set, search all dated observations of each party.
    # b represents the grant to the first side in the second policy.
    return tuple(max(0,max(a[x]+y.bit_count()-b[y]-s.bit_count()
        for x,y in product(subs(s),repeat=2))) for s in range(len(a)))
def endpoints(pool,n):
    return [tuple(f(col) for col in zip(*pool)) for f in (min,max)]

def check_one(n,l,pool,slacks):
    # Enumerate all interim grants locally. Prefer a larger A at equal totals.
    if not pool:
        yield query(n,0,0,0,l),'inconsistent';return
    N=list(indices(n));lower,upper=endpoints(pool,n)
    need(lower in pool and upper in pool,'missing endpoints')
    data=[]
    for s in N:
        choices=subs(s);cap=s.bit_count()
        big_a=max(upper[x] for x in choices)
        big_b=max(y.bit_count()-lower[y] for y in choices)
        peak=big_a+big_b
        need(peak-cap==upper[s]-lower[s],'gap')
        data.append((lower[s],upper[s],peak,big_a,big_b))
    for p,q in slacks:
        left=[];right=[];out=[]
        for s in N:
            lo,hi,peak,big_a,big_b=data[s]
            cap=s.bit_count()
            eligible=[(a+b,a,b)for a in range(cap+1) for b in range(cap-a+1)
                if a+big_b<=cap+p and big_a+b<=cap+q]
            amount=max(k for k,_,_ in eligible)
            # The theorem also attains this optimum in the two feasible projection intervals.
            _,a,b=max(z for z in eligible if lo<=z[1]<=hi and cap-hi<=z[2]<=cap-lo)
            need(amount==a+b,'lost optimum')
            left.append(a);right.append(b)
            need(cap-amount==max(0,hi-lo-p-q),'wrong price')
            out.append((query(n,s,p,q,l),join(('ok',lo,hi,hi-lo,peak,a,b,cap-amount))))
        need(nondecreasing(left) and nondecreasing(right),'nonmonotone interim')
        need(all(left[s]==u and right[s]==s.bit_count()-u for s,u in l),'changed a supplied row')
        for s in N:
            lo,hi,peak,big_a,big_b=data[s]
            need(all(left[x]+big_b<=s.bit_count()+p and big_a+right[x]<=s.bit_count()+q for x in subs(s)),'cross exposure')
            need(all(left[x]+right[y]<=s.bit_count()for x,y in product(subs(s),repeat=2)),'interim excess')
        yield from out

def direct(n,first,second):
    # Minimize the two worst overages separately over all pairs of complete policies.
    l,A=first;m,B=second
    pairs=list(product(A,B))
    costs={(a,b):(max(paired(a,b)),max(paired(b,a)))for a,b in pairs}
    left=min(x for x,y in costs.values());right=min(y for x,y in costs.values())
    low,high=endpoints(A,n);lo,hi=endpoints(B,n)
    chosen=[min((abs(a[s]-b[s]),a[s],b[s])for a,b in pairs)for s in indices(n)]
    fixed=(tuple(a for _,a,b in chosen),tuple(b for _,a,b in chosen))
    need(costs.get(fixed)==(left,right),'pointwise choices do not fit one pair of plans')
    need(((left,right)==(0,0))==bool(set(A)&set(B)),'merge')
    tests={(0,0),(left,right),(max(0,left-1),right),(left,max(0,right-1))}
    for s in indices(n):
        worst=max(paired(a,b)[s]for a,b in pairs)
        other=max(paired(b,a)[s]for a,b in pairs)
        _,a,b=chosen[s]
        prefix=('pair',low[s],high[s],lo[s],hi[s],worst,other,left,right,a,b)
        for p,q in sorted(tests):
            permitted=any(u<=p and v<=q for u,v in costs.values())
            yield query(n,s,p,q,l,m),join((*prefix,int(permitted)))
def small():
    for n in range(4):
        policies=list(earlier.all_rules(n))
        # The marked rows are tested by one-entry replacement, with no reconstruction formula.
        whole=set(policies)
        critical={}
        for a in policies:
            critical[a]={i for i in indices(n) if any(
                a[:i]+(v,)+a[i+1:]in whole for v in range(i.bit_count()+1) if v!=a[i])}
        valid=[];stats=Counter();total=0
        for l in earlier.partial(n):
            total+=1
            pool=earlier.fits(policies,l)
            if pool:
                valid.append((l,pool))
                common,high=endpoints(pool,n)
                worst=max(x-y for x,y in zip(high,common))
                stats[worst]+=1
                need(all((critical[a]<=set(dict(l)))==(worst==0) for a in pool),'essential row criterion')
                need(all(any(a[x]==v for a in pool) for x in indices(n)
                         for v in range(common[x],high[x]+1)),'row skipped')
            yield from check_one(n,l,pool,product(range(n+1),repeat=2))
        if n==3:
            valid=[(l,pool)for l,pool in valid if len(l)in (0,1,8)]
        print('BATCH',n,'ledgers',total,'consistent by width',dict(sorted(stats.items())),
              'ordered compatible-input trials',len(valid)**2,flush=True)
        for l,m in product(valid,repeat=2):yield from direct(n,l,m)

def extra():
    # Five named receipts. Enumerate the entire policy universe with B22's color generator.
    policies=isolate(desk/'below-the-roof/check.py').policies
    menus=[(),((3,2),),((3,2),(4,0)),((3,2),(4,0),(8,0)),((3,2),(28,0)),((31,2),)]
    retained=[[]for _ in menus]
    for s in policies(5):
        row=tuple(map(int,s))
        for i,m in enumerate(menus):
            if all(row[x]==v for x,v in m):retained[i].append(row)
    need(len(retained[0])==395094 and len(retained[4])==1,'five-receipt witness')
    for l,pool in zip(menus,retained):
        lo,hi=endpoints(pool,5)
        print('FIVE',note(l)or'blank','complete policies',len(pool),'worst',max(x-y for x,y in zip(hi,lo)))
        yield from check_one(5,l,pool,product(range(6),repeat=2))

def cases():
    yield from small()
    yield from extra()
    yield from [
        ('hold 17 131071 0 0','ok 0 17 17 34 0 0 17'),
        ('hold 17 131071 9 9','ok 0 17 17 34 9 8 0'),
        ('hold 1 1 0 0 1=0 1=0','ok 0 0 0 1 0 1 0'),
        ('hold 1 1 0 0 1=0 1=1','inconsistent'),
        ('pair 3 3 1 1 0=1 |','inconsistent'),
        ('hold 1 0 0 0 1=2','inconsistent')]
    for malformed in ['','hold 0 0 0','hold 1 2 0 0','hold 18 0 0 0','hold 1 0 0 0 1=1=1',
       'pair 1 0 0 0','pair 3 0 0 0 | |','hold 1 0 0 0 |','hold 1 0 0 0 2=1',
       'pair 1 0 0 0 01=1 |','hold 1 0 -1 0','hold 1 0 18 0','hold 2 0 0 0 1=٠','hold 1 0 0 0 '+'1=0 '*257]:
        yield malformed,'invalid'

def main():
    qs=[];ref=[]
    for q,y in cases():qs.append(q);ref.append(y)
    need(len(qs)==len(set(qs)),'duplicate test input')
    h=hashlib.sha256();visit(h,qs,ref)
    print('ROWS',len(qs),h.hexdigest(),flush=True)
    with TemporaryDirectory()as d:
        for level in (0,3):
            exe=build(d,here/'reader.rs',level)
            for rev in (False,True):
                got=send(exe,qs[::-1]if rev else qs)
                if rev:got.reverse()
                if got!=ref:
                    i=next(i for i,(a,b)in enumerate(zip(got,ref,strict=True))if a!=b)
                    raise ValueError((i+1,qs[i],got[i],ref[i]))
                index=qs.index('hold 5 31 1 1 3=2')
                need(got[index]=='ok 2 5 3 8 3 1 1','illustration')
                got[index]='ok 2 5 3 8 3 2 0'
                need(next(i for i,(x,y)in enumerate(zip(got,ref))if x!=y)==index,'hold control')
                print('PASS Rust',level,'reverse',rev,'false no-hold rejected at',index+1)
            answers=send(exe,(here/'examples.txt').read_text().splitlines())
            if level==0:print('EXAMPLES',answers)
if __name__=='__main__':main()
