"""Ordinary integer checks for the prime triangle, the tied pair and the handoff."""
from math import comb,isqrt,factorial
from fractions import Fraction
from pathlib import Path
import hashlib,json
BASE=Path(__file__).resolve().parent

def need(ok,*msg):
    if not ok:raise ValueError(msg)

def primes(B):
    return [p for p in range(3,B+1,2) if all(p%i for i in range(2,isqrt(p)+1))]

def count(n,k):
    return sum(comb(n,j) for j in range(k+1))

def triangle():
    t=[1]
    rescues=[[],[],[],[],[],[]]
    cases=0
    for s in range(1,17):
        t=[1-s%2]+[2*t[i-1]-t[i] for i in range(1,s)]+[1]
        direct=[1-2**j*sum((-1)**i*comb(j+i,j) for i in range(s-j)) for j in range(s+1)]
        need(t==direct,s)
        for i in range(1,s):
            for j in range(s):
                a=2**i*t[j]-2**j
                need(a and a%2**min(i,j)==0 and abs(a)//2**min(i,j)<2**(s-1)*(1+2**(s-2)),s,i,j)
        for p in primes(257):
            k=p-1-s
            if k<1:continue
            values=[count(r,k)%p for r in range(p)]
            need(all(values[p-1-j]*2**j%p==t[j]%p for j in range(s+1)),p,s)
            if p>2*k+3:continue
            full=len({pow(2,i,p) for i in range(p-1)})==p-1
            blocked=[]
            for b in range(p-1):
                i=p-1-b
                repair=any((2**i*t[j]-2**j)%p==0 for j in range(s))
                good=not full or b<=k or repair
                need(good==(pow(2,b,p) in values),p,k,b)
                if not good:blocked.append(b)
                if s<=6 and full and b>k and repair:rescues[s-1].append((p,i))
            if k==16 and p==19:need(blocked==[17],blocked)
            if k==24 and p==29:need(blocked==[25,26,27],blocked)
            cases+=1
    exact=[[],[],[(5,1),(5,2)],[(11,1),(13,3)],[(13,4),(19,2),(19,3),(61,4)],
           [(11,2),(11,4),(13,2),(13,5),(19,1),(19,2),(37,4),(59,1),(61,2)]]
    need([sorted(row) for row in rescues]==exact,rescues)
    print("Matched",cases,"near-prime cases through 257 and all triangle entries through 16.")
    print("Restored:",exact)

def polynomials():
    # Expand in z = 2n - 13, then take the high half of the square root.
    p=[0]*17
    falling=[1]
    for i in range(17):
        m=2**(16-i)*factorial(16)//factorial(i)
        for j,x in enumerate(falling):p[j]+=m*x
        new=[0]*(len(falling)+1)
        for j,x in enumerate(falling):
            new[j]+=x*(13-2*i)
            new[j+1]+=x
        falling=new
    top=[Fraction(1)]
    for i in range(1,9):
        top.append((Fraction(p[16-i])-sum(top[j]*top[i-j] for j in range(1,i)))/2)
    h=[int(x*4**8) for x in top[::-1]]
    need(all(x*4**8==y for x,y in zip(top[::-1],h)),h)
    text=(BASE/'Sixteen.lean').read_text()
    for label,values in [('count16',p),('fit16',h)]:
        row=text.split('def '+label+' : Tape :=')[1].splitlines()[1]
        need(json.loads(row.strip())==values,label)
    return p,h

def val(poly,n):
    r=0
    for a in poly[::-1]:r=r*(2*n-13)+a
    return r

def look():
    p,h=polynomials()
    a=factorial(16)*2**16
    e=72761
    target=a<<e
    second=isqrt(target<<32)+1
    need((second-1)**2<=target<<32<second**2,'root bound')
    parts=(BASE/'ControlPath.lean').read_text().split('def proposed : ℕ :=')[1].split('].foldl')[0].strip()[1:]
    z=0
    for word in parts.split(','):z=z*2**384+int(word.strip(),16)
    need(z==second-1,'incorrect square-root witness')
    for prime in [17,19]:
        mod=prime**4
        table={};collisions=[];candidate=[[] for _ in range(4)]
        row=[1]*17
        for n in range(mod):
            x,y=val(p,n),val(h,n)
            need(x%mod==a*row[16]%mod,n)
            pair=x%mod,y%mod
            if pair in table:collisions.append((table[pair],n))
            table[pair]=n
            for d in range(1,5):
                t=prime**d
                if n<t and (x-target)%t==0 and (y-second)%t==0:candidate[d-1].append(n)
            for j in range(16,0,-1):row[j]=(row[j]+row[j-1])%mod
        expected=[[1,9],[43,52],[43],[]] if prime==17 else [[],[],[],[]]
        need(candidate==expected,prime,candidate)
        need(collisions==([(26053,79527)] if prime==17 else []),prime,collisions)
        print('Exhaustive',mod,'rows. Ties',collisions,'and target',candidate)
    left,right=1,9
    q=17
    for d in range(1,25):
        need(val(p,left)==a*count(left,16) and val(p,right)==a*count(right,16),d)
        need((val(p,left)-val(p,right))%q==0 and (val(h,left)-val(h,right))%q==0,d)
        pairs=[(x,y) for x in range(left,17*q,q) for y in range(right,17*q,q)
                if (val(p,x)-val(p,y))%(17*q)==0 and (val(h,x)-val(h,y))%(17*q)==0]
        need(len(pairs)==1,d,pairs)
        left,right=pairs[0]
        q*=17
    print('All 24 lifts checked. Control 33',count(33,16))
    need(count(33,16)==2**32 and (val(h,33)-isqrt(a<<64)-1)%17!=0,'halfway')
    print("PASS integer controls")
if __name__=='__main__':
    triangle()
    look()
