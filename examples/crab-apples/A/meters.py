"""Direct integer predictions and a small tree of all surviving endings."""
from math import comb,factorial,isqrt,gcd
from fractions import Fraction
from functools import cache
from itertools import product

@cache
def s(n,k):
    return sum(comb(n,j)for j in range(k+1))


def period(m,k):
    h=m
    for p in range(2,k+1):
        if m%p==0 and all(p%j for j in range(2,p)):
            a=p
            while a<=k:
                h*=p
                a*=p
    return h


bases=(2,17,19,29,37,43,113)
def phase(p,k):
    x=1
    while x*p<=k:x*=p
    return x


def common(k,b,d):
    # Lift by complete period offsets at each preceding precision.
    x=0;length=1
    for p in bases:
        offset=phase(p,k)
        a=2*k+1
        for level in range(1,d+1):
            modulus=p**level
            jump=offset*p**(level-1)
            a=next(a+t*jump for t in range(p)if s(a+t*jump,k)%modulus==pow(2,b,modulus))
        length_p=offset*p**d
        x+=length*((a-x)*pow(length,-1,length_p)%length_p)
        length*=length_p
    assert 0<=x<length and x<1<<128
    return x


@cache
def fit():
    # Coefficients in z=2n-13 of 2^16*16! S_16((z+13)/2).
    polynomial=[0]*17
    prod=[1]
    for j in range(17):
        for i,c in enumerate(prod):
            polynomial[i]+=c*(1<<(16-j))*factorial(16)//factorial(j)
        prod=[x*(13-2*j)+y for x,y in zip(prod+[0],[0]+prod)]
    top=[Fraction(1)]
    for r in range(1,9):
        top.append((polynomial[16-r]-sum((top[i]*top[r-i]for i in range(1,r)),Fraction()))/2)
    assert all((v*65536).denominator==1 for v in top)
    return [int(v*65536)for v in top]


target=isqrt(factorial(16)<<72809)+1
scale=factorial(16)<<16
def pair(d,n):
    m=17**d
    y=0
    for c in fit():y=y*(2*n-13)+c
    return [(scale*(s(n,16)-(1<<72761)))%m,(y-target)%m]


def frontier(p,maxd):
    prior=[0]
    for d in range(1,maxd+1):
        full=[n+t*p**(d-1)for n in prior for t in range(p)]
        yield from ((d,n)for n in full)
        if p==19:prior=[n for n in full if s(n,16)%p**d==pow(2,1031,p**d)]
        else:prior=[n for n in full if pair(d,n)==[0,0]]


def cases(i):
    if i==87:
        return [(m,k,n,h)for m,k,n in product(range(1,17),range(1,8),(0,11))
                for h in range(1,period(m,k)+1)]+[(42,17,n,h)for n in range(18)for h in (1568,21168,42336)]
    if i==88:return [(k,2*k+4032,d,common(k,2*k+4032,d))for k in range(14,27,2)for d in (1,2,3)]
    if i==89:return list(frontier(19,9))
    if i==91:return list(frontier(17,4))
    if i==93:return [(k,a,n,t)for k in range(2,25) for a in range(5)for n in range(k+2)for t in (2,3,5)]
    if i==99:return [(m,)for m in range(2048)]
    raise ValueError(i)


mods=[m for m in range(20,35)if 420%m]
lo,hi=888031,1332044
def extension(n):
    return s(n,7)if n>=0 else sum((-1)**j*comb(-n+j-1,j)for j in range(8))


@cache
def bitsets(m):
    anchor=(420*extension(27-m))%m
    candidates=bytes(420*x%m==anchor for x in range(lo,hi+1))
    gaps=bytes(420*x%m==0 for x in range(1,hi-lo+1))
    return int.from_bytes(candidates,'little'),int.from_bytes(gaps,'little')


@cache
def all_bits(n):
    return int.from_bytes(b'\x01'*n,'little')


def solve(i,q):
    if i==87:
        m,k,n,h=q
        return [int((s(x,k)-s(x+h,k))%m==0)for x in range(n,n+k)]
    if i==88:
        k,b,d,n=q
        return [s(n,k)%p**d for p in bases]+[pow(2,b,p**d)for p in bases]+[pow(2,b,67)]+[s(x,k)%67 for x in range(67)]
    if i==89:
        d,n=q
        a=s(n,16)%19**d;b=pow(2,1031,19**d)
        return [a,b,int(a==b)]
    if i==91:
        a,b=pair(*q)
        return [a,b,int(a==b==0)]
    if i==93:
        k,a,n,t=q
        mod=1<<(2*a+3)
        q0=1<<(k.bit_length()-1+a)
        x,y=s(n,k),s(n+q0,k)
        prediction=x+t*(y-x)
        z=s(n+t*q0,k)
        return [v%mod for v in [x,y,prediction,z,z-prediction]]
    selected=q[0]
    candidates=all_bits(hi-lo+1)
    gaps=all_bits(hi-lo)
    for j,m in enumerate(mods):
        if (selected>>j)&1:
            possible,shift=bitsets(m)
            candidates&=possible
            gaps&=shift
    assert candidates
    return [candidates.bit_count(),lo+((candidates&-candidates).bit_length()-1)//8,
            lo+(candidates.bit_length()-1)//8,int(gaps==0)]


def inspect(i,rows):
    table=dict(rows)
    if i==87:
        assert all(all(a)==(h%period(m,k)==0)for (m,k,n,h),a in rows)
        assert table[42,17,0,1568]==[1]*16+[0]
        assert all(table[42,17,n,21168][0]==n%2 for n in range(18))
        return "The full k-comparison test selected precisely the predicted multiples. Shift 1,568 at modulus 42 fools the first sixteen comparisons. Halving 42,336 keeps exactly the odd starts for a single comparison."
    if i==88:
        for (k,b,d,n),r in rows:
            assert r[:7]==r[7:14] and r[14]not in r[15:]
            assert s(n,k)<1<<b
            if d>1:
                prev=common(k,b,d-1)
                assert all((n-prev)%p**(d-1)==0 for p in bases)
        assert all(v[14]==24 for (k,b,d,n),v in rows if k==18)
        return "A single coherent row passed all seven meters at every tested depth for each allowance. At 18 swaps the eighth meter needs 24 modulo 67. No one of the 67 possible endings gives it."
    if i in (89,91):
        p,levels=(19,9)if i==89 else (17,4)
        live=[[0]]
        for d in range(1,levels+1):
            tested={n for (j,n),a in rows if j==d}
            assert tested=={x+t*p**(d-1)for x in live[-1]for t in range(p)}
            live.append(sorted(n for n in tested if table[d,n][-1]))
        if i==89:
            assert list(map(len,live))==[1,1,19]+[38]*7
            assert {x%361 for x in live[3]}=={214,290}
            for d in range(3,10):assert len({n%19**(d-1) for n in live[d]})==2
            return "At depth two, 19 endings pass. Exactly 214 and 290 have children. At depths three through nine, all 38 survivors come from just two preceding endings at each step."
        assert target%83521==16254
        assert live==[[0],[1,9],[43,52],[43],[]]
        assert table[3,332][-1]==0 and 332%17==9
        return "Removing row 1 leaves 52 with the same final digit. Only 43 survives depth three, fixing digit 9. The fourth reading eliminates even 43. An empty set names no digit."
    if i==93:
        assert all(v[-1]in [0,1<<(2*a+2)]for (k,a,n,t),v in rows)
        assert table[16,3,17,2][-1]==256
        assert len({(k,a)for (k,a,n,t),v in rows if v[-1]})==23*5
        return "The first 2a+2 prediction bits always match here. For every tested allowance and spacing a start exposes the next error. At rows 17, 145 and 273 it is exactly 256 modulo 512."
    before=sum(1<<j for j,m in enumerate(mods)if m<=28)
    assert table[before,][:3]==[2,989614,1285624]
    assert table[before|(1<<mods.index(29)),][:3]==[1,1285624,1285624]
    assert [(420*x)%29 for x in [extension(-2),1285624,989614]]==[2,2,20]
    assert sum(a[0]==1 and not a[-1]for _,a in rows)==10
    return "One more backward reference, −2, rules out 989,614 at modulus 29. Of the 2,048 menus, ten isolate the actual answer without separating every other possible count."
