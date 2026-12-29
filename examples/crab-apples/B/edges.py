"""When does a finite certificate actually change its answer?"""
from functools import cache
from math import prod
from fractions import Fraction

PERIOD = 1<<83
MASS = 598566371486443418719064
RATE = Fraction(61890312227474923184,10**21)
START = 981793567502572060797448
LAST = 1624494070107157953509376
POOL = 1574122160956548404568
FIRST = 1650509502228355999000049


def cases(i):
    if i == 13:
        return [(START+d,) for d in range(-64,65)] + [(10**24,), (1<<80,), (PERIOD,)]
    if i == 14:
        return [(n,x) for n in range(1,9) for x in range(1<<n)]
    if i == 15:
        return [(a,b,n) for a in (138,394,650) for b in range(2) for n in range(40,55)]
    if i == 119:
        return [(k,p) for k in range(1,17) for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43)]
    if i == 148:
        return [(LAST+d,) for d in range(-6144,6145)] + [(FIRST,), (PERIOD,)]
    raise ValueError(i)


def ceil_frac(q):
    return -(-q.numerator//q.denominator)


@cache
def entry(a,bit,n):
    # Clear the odd denominator all at once. v2(A-j) <= 7 here.
    A = (1<<n)-(1<<40)+a
    den = [A-j for j in range(128)]
    odd = prod(d//(d&-d) for d in den)
    weights = [128*odd//d for d in den]
    x = bit
    for e in range(1,62):
        term = 1
        val = 0
        for j,w in enumerate(weights):
            if j>e+5 or j>x:
                break
            val += w*term
            term = (-2*term*(x-j))//(j+1)
        assert val%(1<<(e+5))==0
        x |= ((val>>(e+5))&1)<<e
    return x


def multiply(a,z):
    return [u-z*v for u,v in zip([0]+a,a+[0])]


@cache
def polynomial(k):
    # F_j = j F_{j-1} + X falling j.
    f = falling = [1]
    for j in range(1,k+1):
        falling = multiply(falling,j-1)
        f = [j*u+v for u,v in zip(f+[0],falling)]
    return f


def gcd_degree(k,p):
    a = [x%p for x in polynomial(k)]
    b = [j*a[j]%p for j in range(1,k+1)]
    while True:
        while b and b[-1]==0:
            b.pop()
        if not b:
            return len(a)-1
        while len(a)>=len(b):
            scale = a[-1]*pow(b[-1],-1,p)
            for j in range(1,len(b)+1):
                a[-j] = (a[-j]-scale*b[-j])%p
            a.pop()
        a,b = b,a


def solve(i,q):
    n = q[0]
    if i == 13:
        raw = Fraction(n*MASS,PERIOD)-831
        z = ceil_frac(raw)
        target = n*RATE
        return [z,target.numerator//target.denominator,int(raw>target),int(z>target)]
    if i == 14:
        n,x = q
        stop = [next((j+1 for j in range(h,n) if (x>>j ^ 58>>(j-h))&1),0)
                for h in range(n)]
        return [int(any(s and s%2==0 for s in stop)),int(any(s%2 for s in stop)),*stop]
    if i == 15:
        a,b,n = q
        x,y = entry(a,b,n),entry(a,b,n+1)
        first = ((x^y)&-(x^y)).bit_length()-1
        return [x,y,first]
    if i == 119:
        return [gcd_degree(*q)]
    if i == 148:
        # Required c is rounded only after forming the interval allowance.
        trim = n//(1<<74)-ceil_frac(Fraction(n,1<<77))
        c = 74+n*POOL//PERIOD
        x = c-trim
        return [c,trim,x,int(6144*x<n),int(6144*c<n)]
    raise ValueError(i)


def inspect(i,rows):
    m = dict(rows)
    if i == 13:
        assert m[START-1,][-2:]==[0,1] and m[START,][-2:]==[1,1]
        assert all((n>=START)==bool(r[2]) for (n,),r in rows)
        assert m[10**24,][0]-m[10**24,][1]==16
        return "Even one position before the continuous guarantee starts, rounding to a whole loss already beats the target. At 10²⁴ positions the lower count beats the integer floor by 16."
    if i == 14:
        assert [x for (n,x),v in rows if n==5 and v[:2]!=[1,1]]==[5,21]
        assert all(v[:2]==[1,1] for (n,_),v in rows if n>=6)
        assert m[8,229][2:8]==[1,5,3,5,7,6]
        return "Five places leave two counterexamples, 5 and 21. Six force both parities on all 64 words. In the 210 witness, the first five comparisons end odd and the sixth ends even."
    if i == 15:
        assert all(x%2==y%2==b and j==n+(0 if b else 4 if a==138 else 1)
                   for (a,b,n),(x,y,j) in rows)
        return "The odd words part at bit n. Even words keep one extra digit at 394 and 650, but four extra at 138. The first comparison there is a 44-bit tie."
    if i == 119:
        assert all(any(not m[k,p][0] for j,p in m if j==k) for k in range(1,17))
        assert m[6,2][0]>0
        good = min(p for (k,p),v in rows if k==6 and v==[0])
        return f"Every degree through 16 has a squarefree reduction. At six, reduction modulo 2 suggests collisions, yet modulo {good} already separates the roots over an algebraic closure."
    if i == 148:
        assert m[LAST,][2]==264403331723170239829 and 6144*m[LAST,][2]==LAST
        assert all((n>LAST)==bool(r[3]) for (n,),r in rows if n>=LAST)
        assert m[LAST+1,][3:]==[1,0]
        return "The paid allowance can reach exactly one in 6,144 at the last boundary. One more start makes the inequality strict. Omitting the correction still permits equality or worse."
    raise ValueError(i)
