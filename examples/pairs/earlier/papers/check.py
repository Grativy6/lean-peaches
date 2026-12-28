"""Literal ledgers, shortest sequences of publications, and deliberately unordered reports."""
from itertools import product,combinations_with_replacement
from collections import Counter,defaultdict
from compare import run,stream

def boards():
    for n in range(1,8):
        match=defaultdict(list)
        for row in product(range(4),repeat=n):
            signs=tuple(x+y for x,y in zip(row,row[1:]+row[:1]))
            match[signs].append(row)
        for signs in product(range(4),repeat=n):
            ledgers=match[signs]
            sweep=[x[0]for x in ledgers]
            mask=0
            for i in range(n):
                for j in range(n):
                    if len({x[i]+x[j]for x in ledgers})>1:mask|=1<<(i*n+j)
            key=sum(s*4**i for i,s in enumerate(signs))
            yield 0,n,key,0,0,len(ledgers),min(sweep,default=-1),max(sweep,default=-1),mask

def statistics(labels):
    groups=defaultdict(list)
    for rank,label in enumerate(labels):groups[label].append(rank)
    sizes=[len(r)for r in groups.values()]
    return len(groups),min(sizes),sum(1<<r[0]for r in groups.values()if len(r)==1)
def partition(n,m):
    tag=0
    for j in range(n):
        if m>>j&1:tag+=1
        yield tag

def prints():
    for n in range(1,15):
        parts={m:statistics(partition(n,m))for m in range(0,1<<n,2)}
        for k in range(1,n+1):
            # One mask per distinct partition, independent of the printed label names.
            individual={m for m,v in parts.items()if v[1]>=k}
            dist={0:0}
            todo=individual-{0}
            q=1
            while todo:
                dist.update(dict.fromkeys(todo,q))
                if len(dist)==len(parts):break
                todo={a|b for a in todo for b in individual if a|b not in dist}
                q+=1
            for m,d in dist.items():yield 1,n,k,m,0,d,*parts[m]
            largest,least,single=1,n,0
            for t in range(n+2):
                for m,d in dist.items():
                    if d!=t:continue
                    c,h,s=parts[m]
                    largest=max(largest,c)
                    least=min(least,h)
                    single|=s
                yield 2,n,k,t,0,largest,least,single

def pies():
    for k in range(1,7):
        limit=2*k
        seen=[]
        for a,b,c,d,e,f in product(range(limit+1),repeat=6):
            if not (a+b==b+c==c+d==d+e==e+f==f+a==limit):continue
            seen.append((a,int(a+c>=limit+2),int(b+d>=limit+2)))
        for t,l,r in seen:
            left=[x for x,i,j in seen if l==i]
            right=[x for x,i,j in seen if r==j]
            both=set(left)&set(right)
            yield 3,k,t,0,0,l,r,len(left),len(right),min(both),max(both)

def gaps():
    for n in range(4,9):
        for k in range(2,n//2+1):
            # Two nonconstant binary reports. Complement and paper order are immaterial.
            fam={m:tuple((m>>t)&1 for t in range(n))
                 for m in range(2,1<<n,2)if k<=m.bit_count()<=n-k}
            for a,b in combinations_with_replacement(fam,2):
                yield 4,n,k,a,b,*statistics(zip(fam[a],fam[b]))
def build():
    yield from boards()
    yield from prints()
    yield from pies()
    yield from gaps()

def control(rows):
    stats=Counter(r[0]for r in rows)
    bykey={r[:5]:r[5:] for r in rows}
    assert len(bykey)==len(rows)
    assert bykey[0,3,21,0,0]==(0,-1,-1,0) # 1,1,1
    assert bykey[0,6,1365*2,0,0][:3]==(3,0,2)
    assert bykey[0,6,sum(s*4**i for i,s in enumerate([1,2,1,1,2,1])),0,0]==(1,0,0,0)
    assert bykey[3,2,2,0,0]==(0,0,3,3,2,2)
    assert bykey[1,5,2,12,0]==(2,3,1,4)
    assert bykey[2,4,2,2,0]==(2,2,0)
    assert bykey[4,4,2,10,12]==(4,1,15)
    assert bykey[1,10,3,56,0][0]==3
    assert bykey[1,10,3,88,0][0]==2
    print('PASS row counts',sorted(stats.items()),'including',sum(not r[5]for r in rows if r[0]==0),'impossible boards')
    print('PASS all twos, positive signs with one ledger, odd impossibility and six two-headline examples')
    print('REJECT same total number of changes gives the same price. Masks 56 and 88 on ten rows',
        bykey[1,10,3,56,0][0],bykey[1,10,3,88,0][0])
    print('REJECT size alone guarantees interval protection. Four ledgers, k=2 and two binary reports',
        bykey[4,4,2,10,12],'versus ordered extremum',bykey[2,4,2,2,0])

spec=dict(run='Two papers · Room A · #158',date='28 Dec 2026',
 question='Can two headlines that each protect every baker together reveal every sale?',
 scope='Fixed labeled rings, nonnegative integers. Each ordered headline class contains at least k possible ledgers. The same closed fair underlies each report.',
 python='Enumerate sales, group them by signs, and inspect actual pair sums. Search all one-paper partitions and combine them at successive depths. Separately group rows by unordered binary labels.',
 rust='Bound the first sale by an alternating walk. Use parity for pair sums, count crowded windows for prices and fill repeated offsets to achieve the most joint classes. Use bit intersections for the control.',
 shared='Same sign convention, rank order, fixed reports and numerical key. The union model assumes interval classes. The comparison and proof clients were made in the same room.',
 finding='With five ledgers and a two-ledger minimum, two separate headlines can expose the middle ledger. To price a given ordered partition, count its most crowded length-k window of cuts.',
 breakdown='All sign strings through seven stalls with entries 0 to 3. Ordered partitions through 14 ledgers. Six uniform boards. Arbitrary pairs of binary partitions through eight ledgers.',
 limits='A report that can return to the same headline after changing can violate the ordered price. The model does not include secret-dependent report choice, extra records or side information.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
