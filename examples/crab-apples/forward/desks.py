"""One small enumeration for each named laboratory. Results are lists of integers."""
from itertools import product,combinations
from functools import lru_cache
from math import isqrt
from collections import Counter

def cases(i):
    if i==4:return [(x,)for x in range(16)]
    if i==16:return [(k,)for k in range(1,257)]
    if i==18:return [(n,k,r) for n in range(1,9)for k in range(n+1)for r in range(n+1)]
    if i==22:return [(n,k) for n in [*range(1,11),17]for k in range(n+1)]
    if i==24:return [(n,p) for n in range(1,10)for p in range(n+1)]
    if i==26:return [(m,a,b)for m in range(1,13)for a in range(m)for b in range(m)]
    if i==28:return [(n,t)for n in range(9)for t in range(2<<n)]
    if i==31:return [(n,x)for n in range(1,11)for x in range((1<<n)-1)]
    if i==33:return [(n,)for n in range(2,2501)]
    if i==55:return list(product(range(65),range(66)))
    if i==56:return list(product(range(729),range(8)))
    if i==123:return [(n,)for n in range(1,5)]
    raise ValueError(i)

def bits(n):return (n-1).bit_length()
def solve(i,c):
    if i==4:
        h,=c
        keys=[2*v+((h>>k)&1)for k,v in enumerate([1,0,1,2])]
        good=sum([d[k]for k in keys]==[1,0,0,2]for d in product(range(3),repeat=6))
        return [int(good>0),good,4-len(set(keys))]
    if i==16:
        k,=c
        outcomes=[(k+2-j)-(k+1)for j in range(k+3)]
        first=next(j for j,g in enumerate(outcomes)if g<0)
        return [first,outcomes.index(0),2*k+3,int(first*k<2*k+3)]
    if i==18:
        n,k,r=c
        panels=list(map(set,combinations(range(n),r)))
        sigs={tuple(int(set(no)<=panel) for panel in panels) for no in combinations(range(n),k)}
        return [len(sigs),bits(len(sigs)),sum(next(iter(sigs)))]
    if i==22:
        n,k=c
        lists=[frozenset(u)for u in combinations(range(n),k)]
        reference=lists[0]
        joint={len(reference & u) for u in lists}
        diagonal={u for u in lists if len(u&u)==k}
        return [len(joint),len(diagonal),bits(len(joint)),bits(len(diagonal))]
    if i==24:
        n,p=c
        return [s for s in range(1<<n)if all(any((j<p)!=(j<q)for j in range(n)if s>>j&1)
                    for q in range(n+1)if q!=p)]
    if i==26:
        m,a,b=c
        book=[1,2,3,4]
        one,two=[{sum(a if j%2 else b for j in seq)%m for seq in combinations(book,k)}for k in [1,2]]
        ok=0 not in one|two
        return [int(ok),int(ok and bool(one&two)),*sorted(one&two)]
    if i==28:
        n,t=c
        vals=[(t>>j)&1 for j in range(n+1)]
        def flips(mask):
            v=vals[0]
            for j,z in enumerate(vals[1:]):
                if not mask>>j&1:v=z
            return int(v==0 and vals[-1]==1)
        answers=[flips(x)for x in range(1<<n)]
        mask=sum(1<<k for k in range(n)if any(answers[j]!=answers[j^(1<<k)]for j in range(1<<n)))
        return [mask,sum(answers)]
    if i==31:
        n,x=c
        r=tuple(j for j in range(n)if x>>j&1)
        books={(j,r[:z]+(j,)+r[z:])for z in range(len(r)+1)for j in range(n)if j not in r}
        lab={j for j,b in books if (len(b)-len(r))%2}
        return [len(lab),len(books),int(len(lab)==1)]
    if i==33:
        n,=c
        divisors=[k for k in range(2,isqrt(n)+1)if n%k==0]
        strict=all(k*k==n for k in divisors)
        return [int(not divisors),int(strict),int(strict and bool(divisors))]
    if i==55:
        n,k=c
        refunds=[d for d in range(129)if ((0,n)if not d else divmod(n,d))==(0,n)]
        band=[d for d in refunds if d<=k]
        return [len(refunds),len(band),int(band==[0])]
    if i==56:
        f,r=c
        transitions=[[f//(3**(3*m+x))%3 for x in range(3)] for m in range(2)]
        labels=[(r>>x)&1 for x in range(3)]
        stable=all(labels[d[x]]==labels[d[y]]for x,y in product(range(3),repeat=2)if labels[x]==labels[y]for d in transitions)
        reply=[]
        for code in range(9):
            g=[code%3,code//3]
            sound=all(labels[g[a]]==a for a in labels)
            queue=[(x,x)for x in range(3)];seen=set(queue)
            for x,y in queue:
                for d in transitions:
                    for v in [x,g[labels[x]]]:
                        pair=d[v],d[y]
                        if pair not in seen:seen.add(pair);queue.append(pair)
            safe=all(labels[x]==labels[y]for x,y in seen)
            reply.extend(map(int,[sound,stable,safe]))
        return reply
    if i==123:
        n,=c
        hist=Counter()
        for word in range(1<<((1<<n)-1)):
            row={j+1 for j in range((1<<n)-1)if word>>j&1}
            if not any((a|b)in row for a,b in combinations(row,2)):
                hist[len(row)]+=1
        return [hist[k] for k in range(max(hist)+1)]
    raise ValueError(i)

def inspect(i,rows):
    d={q:v for q,v in rows}
    if i==4:
        assert sum(t[0]for t in d.values())==8 and d[0,][0]==0
        return "Eight of the 16 hints suffice. Every successful hint separates Fresh and Copy."
    if i==16:
        assert all(t[:2]==[2,1] and t[-1]for t in d.values())
        return "In all 256 elections the first strict reversal costs two. One unit can only produce a tie."
    if i==18:
        assert d[4,2,3]==[6,3,2] and d[4,2,4]==[1,0,1]
        return "With four seats and two refusals, three-person panels distinguish six histories. Four-person panels distinguish just one response pattern."
    if i==22:
        assert d[17,8]==[9,24310,4,15]and d[17,16]==[2,17,1,5]
        return "At eight of seventeen, the overlap needs four bits from a joint observer or fifteen per separate observer. At sixteen of seventeen it needs one or five."
    if i==24:
        assert d[2,1]==[3]and d[2,0]==[1,3]
        return "For every tested interior cutoff, the two adjacent draws are necessary and sufficient. Only the single inside neighbor is needed at an endpoint."
    if i==26:
        dual=[c for c,v in rows if v[1]]
        assert min(q[0]for q in dual)==5 and d[3,1,1][:2]==[1,0] and d[5,1,2]==[1,1,2]
        return f"{len(dual)} ordered weight pairs meet both requirements. Modulus five is the first, with weights one and two."
    if i==28:
        assert d[2,6]==[3,1] and d[2,7]==[0,0]
        return "Changing only the writer of a repeated yes can reverse the replay. For no, yes, yes both labels matter even though one verdict change is visible."
    if i==31:
        n=sum(x[-1]for x in d.values())
        assert n==55 and d[4,7]==[1,4,1] and d[4,3]==[2,6,0]
        return "55 survivor sets identify the label. With three of four still present, the missing label is certain but its old place has four possibilities."
    if i==33:
        assert d[49,]==[0,1,1]and d[50,]==[0,0,0]
        return f"Stopping before equality misses {sum(t[2]for t in d.values())} composite numbers through 2,500, including 49."
    if i==55:
        assert d[17,17]==[112,1,1] and d[17,18]==[112,2,0]
        return "112 divisors through 128 give the same refund on 17. Moving the cutoff from 17 to 18 doubles the size of zero’s bucket."
    if i==56:
        outcomes=Counter(tuple(row[j:j+3])for row in d.values()for j in range(0,len(row),3))
        assert sum(outcomes.values())==52488 and all(not a or b==c for a,b,c in outcomes)
        assert outcomes[0,1,0] and outcomes[0,1,1]
        return f"Among 52,488 systems, {outcomes[0,1,0]:,} have stable reports and an unsound restore that fails. No sound restore breaks the stability criterion."
    if i==123:
        assert d[1,]==[1,1] and d[2,]==[1,3,1] and len(d[4,])==7
        return "One to four lamps distinguish one occupied site on frames of at most 1, 2, 3 and 6 sites respectively. Only one unordered six-site family reaches the last bound."
    raise ValueError(i)
