"""Exact binomial counts, rational square fits and lifts of ordinary row endings."""
from pathlib import Path
from fractions import Fraction
from functools import cache
from math import comb,factorial,isqrt,lcm

excerpt,*record=Path(__file__).with_name('square-data.txt').read_text().splitlines()
spots=list(map(int,record))
first=187695739
target=1<<4200
product=131071*524287*8191*29


def cases(i):
    if i==100:return [(d,n)for d in range(91,97)for n in sorted({x-j for x in spots for j in (0,1)})]
    if i==103:
        return ([(0,m,j,d)for m in [9,10]for j in (0,1)for d in range(61)]+
                [(1,first+a,t)for t in range(1,34)for a in range(97-t)])
    if i==104:return [(m,j)for m in range(1,33)for j in range(m+1)]
    if i==105:return [(d,l)for d in [6,7,16,17,40]for l in range(9)]+[(40,7,x)for x in (24954852999181,19924953071636)]
    if i==110:return [(k,d,l)for k in (14,46)for d in range(1,16)for l in range(1,10)]
    raise ValueError(i)


def order(n):
    assert n>0
    return (n&-n).bit_length()-1


def legal(k,n):
    return sum(comb(n,j)for j in range(k+1))


@cache
def fit(m):
    # Descending powers of z=2*n-2*m+3 in 2^(2m) (2m)! S_(2m)(n).
    k=2*m
    p=[0]*(k+1)
    falling=[1]
    for j in range(k+1):
        for i,c in enumerate(falling):p[k-j+i]+=c*(1<<(k-j))*factorial(k)//factorial(j)
        falling=[a+(k-3-2*j)*b for a,b in zip(falling+[0],[0]+falling)]
    for x in [0,2*k+1]:
        assert evaluate(p,2*x-k+3)==(1<<k)*factorial(k)*legal(k,x)
    h=[Fraction(1)]
    for j in range(1,m+1):
        h.append((Fraction(p[j])-sum(h[a]*h[j-a]for a in range(1,j)))/2)
    return h


def evaluate(coeff,x):
    v=0
    for c in coeff:v=v*x+c
    return v


@cache
def scaled(k):
    f=[v*(1<<k)for v in fit(k//2)]
    assert all(v.denominator==1 for v in f)
    return tuple(int(v) for v in f)


@cache
def word(k,n):
    v=evaluate(scaled(k),2*n-k+3)
    a={14:11,20:28,46:28}[k]
    assert v%(1<<a)==1<<(a-1)
    return v>>a


@cache
def zeros(k,d):
    h=1<<(k.bit_length()-1)
    if not d:return list(range(h))
    half=h<<(d-1)
    return sorted(x for a in zeros(k,d-1)for x in (a,a+half) if legal(k,x)%(1<<d)==0)


def solve(i,q):
    if i==100:
        d,n=q
        v=legal(24,n)
        delta=v-target
        top=4200-delta.bit_length() if 0<delta<target else -1
        return [v.bit_length(),order(v),delta%product,top,int(top>=125-d and delta%(product<<d)==0)]
    if i==103:
        if q[0]==0:
            _,m,j,d=q
            return [isqrt(factorial(2*m)<<(6*m+j+2*d))]
        _,s,t=q
        a=s-first
        snippet=excerpt[a:a+t]
        return [int(snippet,2),int('0'not in snippet),int('0'not in excerpt[a-27:a])if a>=27 else -1]
    if i==104:
        m,r=q
        h=fit(m)
        return [h[r].denominator,lcm(*(x.denominator for x in h[:r+1])),1 if m%2==0 else 1<<order(factorial(m))]
    if i==105:
        d,l=q[:2]
        if len(q)==3:
            x=q[2]
            return [legal(20,x)%(1<<40),word(20,x)%64,word(20,x)%128]
        readings=[(n,word(20,n)%(1<<l))for n in zeros(20,d)]
        groups={}
        bits=d+4
        for x,w in readings:
            if w in groups:bits=min(bits,order(x-groups[w]))
            groups[w]=x
        return [len(readings),len(groups),bits,*[x for pair in readings for x in pair]]
    k,d,l=q
    period=1<<(d+k.bit_length()-1)
    space=1<<l
    raw=sorted({y%space for n in zeros(k,d)for y in range(n,max(space,period),period)})
    words=sorted({word(k,n)%space for n in raw})
    assert len(raw)==len(words)
    return [len(raw),*raw,*words]


def inspect(i,rows):
    t=dict(rows)
    if i==100:
        assert spots[1]==spots[2] and [t[d,n][3]for d,n in enumerate(spots,91)]==[37,32,32,30,29,29]
        assert [d for d in range(91,97)if any(r[-1]for (p,n),r in rows if p==d)]==[91,93,96]
        assert all(t[d,n][2]==0 and t[d,n][1]>=d for d,n in enumerate(spots,91))
        assert not any(t[d,n-1][-1]for d,n in enumerate(spots,91))
        return "The same row clears both 92 and 93 low bits. It fits 32 high digits but fails 33. Of these six splits of 125 digits, only 91, 93 and 96 at the low end have supplied matches."
    if i==103:
        start=187695771
        assert [q[1]for q,r in rows if q[0]and q[2]==32 and r[1]]==[start]
        assert not any(r[1]for q,r in rows if q[0]and q[2]==33)
        assert t[1,start,32][2]==0 and t[1,start+27,5][1:]==[1,1] and t[1,start+27,6][1:]==[0,1]
        return "The excerpt has one run of 32 ones and none of 33. Requiring 27 earlier ones moves the start from 187,695,771 to 187,695,798. There are then five more ones before the zero."
    if i==104:
        assert all(t[m,m][1]==t[m,m][2]for m in range(1,33))
        assert t[9,9][1]==128 and any(64%v.denominator for v in fit(9))and t[10,10][1]==1
        return "For all 32 half-allowances the final denominator agrees with the parity rule. At 18 swaps the minimum scale is 128. At 20 it is one."
    if i==105:
        assert all(v[2]==(0 if q[1]<7 else max(q[1]+1,q[0]-1))for q,v in rows if len(q)==2)
        pair=[v for q,v in rows if len(q)==3]
        assert sorted(pair)==[[0,61,61],[0,61,125]]
        return "The supplied rows both end in forty count zeros and read 61 through six fit digits, yet their parities differ. The seventh digit gives 61 versus 125. In the full forty-zero block it determines 39 low row bits."
    fakes=[]
    for (k,d,l),r in rows:
        base=t[k,15,9]
        goal=k-2
        assert base[0]==goal
        stable={v%(1<<l)for v in base[1+goal:]}
        labels=set(r[1+r[0]:])
        assert stable<=labels
        if len(labels)==goal and len(stable)<goal:fakes.append((k,d,l))
    assert fakes==[(14,d,4)for d in range(3,12)]+[(46,5,6),(46,9,7),(46,10,7)]
    assert len({w%64 for w in t[46,15,9][45:]})==41
    assert len({w%128 for w in t[46,15,9][45:]})==43
    return "Twelve settings give the deeper total while losing distinctions. At 46 swaps, six digits and five zeros trade three merged labels for three extras. Seven digits with nine or ten zeros trade one for one."
