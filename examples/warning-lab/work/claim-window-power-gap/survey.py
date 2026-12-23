"""Finite cross-checks of the rounding experiment and the fixed-width theorem boundaries."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from math import comb,gcd
import json
ROOT=Path(__file__).resolve().parent

def need(test,why):
    if not test:raise ArithmeticError(why)

def keep(name,data):
    p=ROOT/name
    if not p.exists():
        with p.open('xb') as f:f.write(data)
    need(p.read_bytes()==data,name)

def costs(N,d,x,q):
    fracs=[F(N,d*j)%1 for j in range(x,x+q)]
    errors=[2*t-1 for t in fracs]
    return sum(errors),sum(map(abs,errors)),fracs

def blocks():
    points=[]
    total=0
    for q in range(2,138):
        x=q*q
        for d in (1,3,17):
            N=d*q**3
            a,b,fracs=costs(N,d,x,q)
            for i,f in enumerate(fracs):
                need(f==F((-i)%q,q)+F(i*i,q*(q*q+i)),('curve',q,i))
            need(abs(a)<=9,('block',q))
            total+=1
            if d==1:
                points.append([q,float(a),float(b)])
    print('PASS',total,'exact reciprocal blocks, lengths 2 through 137')
    return points

def interval_tests():
    # The integer condition and direct enumeration deliberately take different routes.
    out=[]
    for n in range(60,16441):
        size=0
        for j in range(1,6):
            exact=n//(137*j)-(n-60)//(137*j)
            actual=sum((n-m)%(137*j)==0 for m in range(60))
            need(exact==actual,('round',n,j))
            size+=actual
        if n in (959,8220,8279,8280):out.append([n,size])
    need(out==[[959,1],[8220,5],[8279,5],[8280,0]],'endpoint')
    need(sum(F(60,137*j) for j in range(1,6))==1,'mean')
    print('PASS',5*(16441-60),'small intervals, including both endpoints')
    return out

def candidates(N,d,B,T,x):
    D=d*x*x
    for q in range(1,B+1):
        lo=q*N//D
        for p in [lo,lo+1]:
            if gcd(q,p)==1 and abs(q*N-p*D)*B<=D:
                return q,p
    raise ValueError(('gap in approximation',N,d,B,T,x))

def mixed():
    normal=rare=tail=0
    for B in (4,8,12,17,29,42):
        T=max(2,B//2)
        for d in (1,3,5,17):
            X=B**3+11
            for a in (1,3,5,9):
                N=d*(X*X//a+79)
                Y=X+20*B+55
                if B*N<=d*Y**2 or B**3*N>d*X**3:continue
                j=X
                while j<Y:
                    if Y-j<B:tail+=1;break
                    q,p=candidates(N,d,B,T,j)
                    if q<T:rare+=1;j+=1;continue
                    need(abs(costs(N,d,j,q)[0])<=9,('run',N,d,j,q,p))
                    normal+=1;j+=q
    print('PASS variable-slope probes',normal,'ordinary blocks,',rare,'short steps and',tail,'tails')

def scales():
    k=1<<11264
    binary=k.to_bytes(1409,'big')
    need(binary==bytes([1])+bytes(1408),'byte order')
    need((17*k*k).bit_length()==22533 and (2*k+1).bit_length()==11266,'17 endpoint')
    need((k-1).bit_length()==11264 and k.bit_length()==11265,'17 sharp input')
    keep('k17.bin',binary)
    counts=0
    for t in range(1,1000001):
        s=t.bit_length()//2 if t.bit_length()%2==0 else (t.bit_length()+1)//2
        need(4**(s-1)<=t<4**s and 1024*(s+8)<(1<<(1928+242*s)),t)
    for s in range(25):
        C=1<<(s+8)
        h=6*s+46
        need(2**(3*(h+2))==C**18 and 2**(45*(s+8))==C**45,'panel')
        need(C**90*(45*(s+8)+1)**2<=C**94,'full weight')
        need(65536*(1<<29)*(2**s)**6<=2**h,'last band')
        need(13*C**(3+94)<=C**99 and C**(3*328+2+33)<=C**1024,'reserve')
        for i in (0,1,1022,1023):
            k=(1<<(1024*(s+8)+i))
            need(k.bit_length()-1>=1024*(s+8) and k<(2*C)**1024,'bucket')
            need(k.bit_length()-1<512*(18+2*s),'power translation')
            counts+=1
    print('PASS one million multiplier choices,',counts,'scale controls and the 1,409-byte sample')
    return sha256(binary).hexdigest()

def direct():
    actual=[]
    for n in range(1,801):
        v=1
        for k in range(1,min(80,n-1)+1):
            v+=comb(n,k)
            if v&(v-1)==0 and n!=2*k+1:
                need(k**1025<(n<<62)**512,('rate',n,k))
                actual.append([k,n])
    need(sorted(actual)==sorted([[1,2**a-1] for a in range(3,10)]+[[2,90],[3,23]]),'controls')
    print('PASS rows 1 through 800 and positive allowances up to 80, with later hits',actual)

if __name__=='__main__':
    view={'blocks':blocks(),'intervals':interval_tests(),'example':scales()}
    direct()
    mixed()
    keep('cells.json',(json.dumps(view,indent=1)+'\n').encode())
    print('PASS display data and k17.bin',view['example'])
