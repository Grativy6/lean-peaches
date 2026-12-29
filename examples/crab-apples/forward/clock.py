"""Explicit histories, direct divisions and rational payments."""
from itertools import product,combinations
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from collections import defaultdict

def cases(i):
    if i==40:return list(product([20,21],range(4)))
    if i==49:return list(product([1,2,4,8,16],range(2)))
    if i==52:return list(product(range(1,8),repeat=4))
    return [(j,)for j in {41:range(2,20),43:range(1,1025),44:range(8192),45:range(1,22),
                           46:range(2,201),47:[*range(26),-1],48:range(9),50:range(65)}[i]]

def prime(n):return n>=2 and all(n%p for p in range(2,isqrt(n)+1))
@lru_cache(None)
def tracks():
    s=[];k=0
    for j in range(1,1145):
        k+=prime(j);s.append(int(prime(j))+2*int(prime(k)))
    return s

def costs(n,cap):
    groups=defaultdict(lambda:defaultdict(list))
    for word in range(1<<n):groups[word.bit_count()][word.bit_length()].append(word)
    out=[]
    for f in range(n+1):
        x={}
        for words in groups[f].values():
            m=len(words)
            j=0 if cap and m%2 else m//2
            for w,u in enumerate(words):x[u]=0 if w<j else 2 if w<2*j else 1
            assert sum(x[u]for u in words)==m and (not cap or len({x[u]for u in words})<=2)
        y={u:2-z for u,z in x.items()}
        spare=[u for u in x if x[u]==1]
        # Match equal masses without sharing support whenever possible.
        if not(cap and len(spare)%2):
            for j in range(len(spare)//2):y[spare[j]]=0;y[spare[-1-j]]=2
        assert sum(y.values())==len(y) and (not cap or len(set(y.values()))<=2)
        out.append(sum(bool(x[u]*y[u])for u in x))
    return [sum(out),*out]

def solve(i,c):
    n=c[0]
    if i==40:
        m=c[1];ref=[7,14] + ([21]if n==21 else [])
        def seen(r):return r[max(0,len(r)-m):]
        return [sum(seen([a,b]+ref[2:])==seen(ref)for a,b in combinations(range(1,21),2))]
    if i==41:
        k=0
        for x in range(1,(1<<n)-1,2):
            word=format(x,'0'+str(n)+'b')
            k+=word in (word+word)[1:-1]
        return [k,int(n>18 and k==0)]
    if i==43:
        result=[];a=tracks()
        for w in range(1,41):
            x=n-1; row=a[x:x+w]
            if row==a[x+w:x+2*w]==a[x+2*w:x+3*w]and 0<sum(t%2 for t in row)<=5 and max(row)>=2:
                result.append(w)
        return [len(result),*result]
    if i==44:
        a=[]
        for speed in (0,1):
            v=n
            for step in [0,0,0,1,0,0,0]:
                if v%2!=step:v=-1;break
                v=((3*v+1)>>speed)if step else v//2
            a.append(v)
        return a
    if i==45:
        h=next(d for d in range(n+2,50)if prime(d))
        last=[1]+[0]*(h-1)+[1]
        while len(last)>1:last=[v+last[-1]for v in last[:-1]]
        return [h,last[0]]
    if i==46:
        keep=sorted((f+1,n-r) for r in range(1,n)for f in range(1,r+1)if f+1<n and f*n==(f+1)*r)
        return [len(keep),*sum((list(k)for k in keep),[])]
    if i==47:
        k=2**n if n>=0 else 262145
        l,r=F(35999156,10**9),F(35999198,10**9)
        m=int((l+r)*k/2)
        assert (r-l)*k<2
        t=[x for x in range(max(m-2,0),min(m+3,k+1))if l<=F(x,k)<=r]
        return [len(t),*t]
    if i==48:
        before={p:4 for p in range(1<<n)}
        for j,charge in enumerate([2,1],n):
            before={p|(b<<j):charge if b else v-charge for p,v in before.items()for b in range(2)}
        assert min(before.values())>=0 and sum(before.values())==4<<n
        counts=defaultdict(int)
        for mask,v in before.items():
            if mask>>n:
                bare=mask% (1<<n)
                counts[bare.bit_length(),bare.bit_count()]+=v
        return [counts[0,0],*[counts[r,w]for r in range(1,n+1)for w in range(1,r+1)],sum(counts.values())]
    if i==49:return costs(*c)
    if i==50:
        w=[1-F(n,128),F(n,128)];fires=[]
        for j in range(1,31):
            shown={(r,a)for r in range(1,len(w))if w[r]>0 for a in range(1,r+1)}
            if j==16:old=shown
            due=j>=16 and any(k not in old for k in shown)and all(a*(j+1)!=(a+1)*r for r,a in shown if a<j)
            charge=w[1] if due else w[1]/2
            if due and charge:fires.append(j+1)
            w=[x-charge for x in w]+[charge]
            assert min(w)>=0 and sum(v*(1<<max(0,r-1))for r,v in enumerate(w))==1
        assert len(fires)<=1
        return [(fires or [0])[0],int(w[0]*128),int(w[19]*(128<<17))]
    if i==52:
        ws=[c[p.bit_length()]for p in range(8)]
        return sorted(n-k for k in range(n+1)if all(v>=k for v in ws))
    raise ValueError(i)

def inspect(i,rows):
    d=dict(rows)
    if i==40:
        assert d[20,2]==[1] and d[21,2]==[13] and d[21,3]==[1]
        return "For changes at 7, 14 and 21, delaying the first snapshot one beat raises the two-date ambiguity from one candidate to thirteen."
    if i==41:
        assert d[18,][0]>0 and d[19,]==[0,1]
        return f"Gap 18 has {d[18,][0]} repeating mixed endings. Gap 19 has none and is the first length meeting both requirements."
    if i==43:
        assert [(k,v)for (k,),v in rows if v[0]]==[(5,[1,6])]
        return "Only start 5 with width 6 survives. The three bars start at 5, 11 and 17."
    if i==44:
        assert d[40,]==[2,1]and [n for (n,),v in rows if 137 in v]==[2920]
        return "Of 8,192 starts, only 2,920 gives 137 under this parity pattern. It uses the ordinary clock."
    if i==45:
        assert d[17,]==[19,262145]and d[16,]==[19,262145]
        return "A prefix of length 17 first fits at 19. Paying for the final change costs 262,144 cases plus one quiet history."
    if i==46:
        assert d[18,][0]==4 and d[19,]==[0]and 9 in d[18,]
        return "Gap 18 has four unchanged paces, including 1/9 becoming 2/18. Gap 19 has none."
    if i==47:
        assert next(k for (k,),v in rows if v[0])==23 and d[23,]==[1,301983]and d[-1,]==[1,9437]
        return "The first fair depth is 23, with 301,983 yes words. The separate 262,145-case population hits the band at 9,437."
    if i==48:
        assert all(z[-1]==3*(2**n)and sum(z[:-1])==z[-1] for (n,),z in rows)
        return "At depth eight, 768 units change later. Each old pattern contributes three, including the quiet prefix."
    if i==49:
        assert d[16,0][0]==42 and d[16,1][0]==23376
        return "At sixteen gaps the constructed overlap rises from 42 to 23,376 when the two-value cap applies. The intermediate columns matter."
    if i==50:
        assert d[0,]==[0,128,0] and d[64,]==[19,0,64] and all(x[0]==19 for x in list(d.values())[1:])
        return "All 64 positive starts settle at 19. The start of one quarter leaves exactly half the weight quiet."
    if i==52:
        assert d[7,4,3,1]==[6,7]
        return "The minimum amount per history limits the next payment. With 7, 4, 3 and 1 units, only 6 and 7 can remain quiet."
    raise ValueError(i)
