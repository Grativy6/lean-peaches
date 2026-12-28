"""Independent, bounded checks for The last three. Python 3.11+, standard library."""
from itertools import combinations
from math import comb,factorial
from pathlib import Path
import json
import extract,sextic,traces

root=Path(__file__).resolve().parent
check=extract.require


def rows():
    found=[]
    for k in range(10):
        for n in range(513):
            count=sum(comb(n,i) for i in range(k+1))
            price=(count+(n>k)-1).bit_length()-(count-1).bit_length()
            truth=(n>0 if k==0 else n>=3 and (n+1).bit_count()==1 if k==1
                   else n==2*k+1 or (n,k) in [(90,2),(23,3)])
            check(price==int(truth),(k,n,'guard'))
            if k>=2 and price:found.append((n,k))
            if k in (4,6,8):
                p=traces.poly[k//2-2]
                check(traces.value(p,n)==factorial(k)*count,'cleared polynomial')
    check(len(found)==10,'outcomes')
    print('PASS 5130 cost comparisons through row 512 and 1539 cleared counts.')
    return sorted(found)


def labels(found):
    def separate(mask,pair):
        return all(x&mask!=y&mask for (x,s),(y,t) in combinations(found,2) if pair or s!=t)
    plans={}
    for pair in (False,True):
        opts=[m for m in range(128) if separate(m,pair)]
        price=min(m.bit_count() for m in opts)
        plans[pair]=[m for m in opts if m.bit_count()==price]
    check(plans[False]==[15,30,78] and plans[True]==[30],plans)
    for n,k in found:
        x=n%16
        y=n//2%16
        check((2 if x%2==0 else 8+x//2 if x<5 else x//2)==k,'low decoder')
        check((90 if y==13 else 2*y+1)==n and (2 if y==13 else 3 if y==11 else y)==k,'shift decoder')
    for i in range(12):
        left,right=({k for n,k in found if (n>>i)&1==j} for j in range(2))
        check(max(len(left),len(right))>=5,('branch',i))
    print('PASS all 128 useful masks. Minimum fixed plans for the limit are 15,30,78. For the pair only 30.')
    print('PASS five surviving limits on one side after every first bit through position 11.')


def apply(p,q,f):
    z=traces.mul(p,q)
    return traces.remainder(z,f)


def forward(row,x):
    out=[0]*6
    for j,term in enumerate(row):
        scale=(x**3-x)//3 if j==3 else x**j
        for k,w in enumerate(term):out[k]+=scale*w
    return out


def partners():
    for t,row in enumerate(extract.read('Generators6','patch')):
        back=sextic.make(t,row)
        for u in range(-12,13):
            p=forward(row[6:],u)
            q=forward(back,u)
            cost=traces.value(sextic.F,t+15*u)
            check(cost%45==0,'divisor')
            expected=(1<<(26+4*row[5]))*(cost//45)**4
            check(apply(p,q,sextic.F)==[expected],('sextic',t,u))
    for name in ('fixed','corr'):
        for j,(a,b,d) in enumerate(extract.read('Data8',name)):
            odd=1 if name=='fixed' else 9 if j<9 else 5 if j<14 else 7
            check(apply(a,b,traces.poly[2])==[odd<<d],'octic partner')
            if name=='corr':
                i=j if j<9 else j-9 if j<14 else j-14
                check(all(c%odd==0 for c in apply([i,-1],a,traces.poly[2])),'division')
                check(traces.value(b,i)%odd==0,'dual division')
    print('PASS 375 sextic product checks and 32 octic pairs, including all 21 correction pairs.')


def pivots():
    B=extract.read('Data8','back')
    fixed=extract.read('Data8','fixRead')
    patch=extract.read('Data8','corrRead')
    standard=extract.read('Data8','baseRead')
    def score(row,tags):
        return sum(a*x+b*y for (a,b),(x,y,_) in zip(row,tags,strict=True))
    bins={}
    for i in range(8):
        take=lambda col:col[:i]+col[i+1:]
        for j,col in enumerate(fixed):
            for k,row in enumerate(B[i]):
                check(score(row,take(col))%(1<<20)==4*(k==j),'upper block')
        v=score(B[i][11],standard[i])
        price=[score(B[i][11],take(col)) for col in patch]
        for a in price[:9]:
            for b in price[9:14]:
                for c in price[14:]:
                    m=v+a+b+c
                    d=(m&-m).bit_length()-1
                    check(0<=d<18,'last column')
                    bins[d]=bins.get(d,0)+1
    check(sum(bins.values())==2520,'number of cases')
    print('PASS octic pivots by order',dict(sorted(bins.items())))


def window_data():
    intervals=[]
    for p in traces.poly:
        E,D,T=traces.coefficients(p)
        pts=[i for i,v in traces.ranges(E,D,T,16) if v]
        k=len(p)-1
        check(len(pts)==k//2,'interval count')
        points=extract.read('Roots'+str(k),'seed')
        check(len(set(z%32 for z in points))==k,'separation')
        depth={4:29,6:76,8:108}[k]
        check(all(not traces.value(p,x)%(1<<depth) for x in points),'depth')
        intervals.append([k,pts,[x%32 for x in points]])
    return intervals


def display(found):
    return 'const data = '+json.dumps(dict(rows=found,intervals=window_data()),separators=(',',':'))+';\n'


if __name__=='__main__':
    extract.verify()
    sextic.check()
    traces.check()
    found=rows()
    labels(found)
    partners()
    pivots()
    check(display(found)==(root/'values.js').read_text(),'illustration data')
    print('PASS the displayed pairs, root intervals and binary seeds. The unbounded argument is in the proof files.')
