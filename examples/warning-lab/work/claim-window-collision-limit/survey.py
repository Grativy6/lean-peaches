"""Rebuild the inverse and cross-check the bounded examples with integer arithmetic."""
from math import isqrt,comb,prod
from pathlib import Path
from fractions import Fraction
from collections import Counter
from itertools import product
import json
BASE=Path(__file__).resolve().parent
if not __debug__: raise ValueError('Run without -O')
def need(ok,*ctx):
    if not ok:raise ValueError(ctx)
P=[124106489267302166625, 43012032399850348800, 7453419167811700440, 861052202555650560, 74604183430928124, 5171246555354880, 298717909653800, 14785453562880, 640283922278, 24758173440, 857765480, 25858560, 790972, 26880, 280, 0, 1]
H=[3764683449368576, 370199211540480, 18649572966400, 724020756480, 25276317696, 880803840, 9175040, 0, 65536]

from fractions import Fraction as F
from math import gcd,factorial
def trim(t):
 while t and t[-1]==0:t.pop()
 return t
def times(p,q):
 v=[0]*(len(p)+len(q)-1)
 for i,a in enumerate(p):
  for j,b in enumerate(q):v[i+j]+=a*b
 return trim(v)
R=trim([a-(1<<32)*b for a,b in zip(times(H,H),P)])
def mono(i,j):
 p=[1]
 for _ in range(i):p=times(p,H)
 for _ in range(j):p=times(p,R)
 return p
def loc(m):
 return sorted([(i,j) for i in range(m//8+1) for j in range(m//7+1) if i*8+j*7<=m],key=lambda u:8*u[0]+7*u[1])
def kernel(cols):
 n=len(cols);d=max(map(len,cols))
 mat=[[col[i] if i<len(col) else 0 for col in cols] for i in range(d)]
 piv=[]
 for j in range(n):
  y=len(piv)
  sel=next((i for i in range(y,d) if mat[i][j]),None)
  if sel is None:continue
  piv.append(j)
  mat[y],mat[sel]=mat[sel],mat[y]
  u=mat[y]
  for i in range(y+1,d):
   v=mat[i]
   if v[j]:
    a,b=u[j],v[j];m=gcd(a,b);a//=m;b//=m
    w=[a*r-b*s for r,s in zip(v,u)]
    m=gcd(*w) or 1
    mat[i]=[q//m for q in w]
 free=[i for i in range(n) if i not in piv]
 assert len(free)==1,(n,d,free)
 ans=[F(int(i in free)) for i in range(n)]
 for i,j in reversed(list(enumerate(piv))):
  ans[j]=-sum(y*z for y,z in zip(mat[i],ans))/mat[i][j]
 import math
 scale=math.lcm(*(y.denominator for y in ans))
 u=[int(y*scale) for y in ans]
 assert all(sum(c[j]*a for c,a in zip(cols,u) if j<len(c))==0 for j in range(d))
 return u
def build():
 a=loc(42);b=loc(43)
 cols=[[0]+mono(*z) for z in a]+[[-v for v in mono(*z)] for z in b]
 r=kernel(cols)
 return dict(zip(a,r)),dict(zip(b,r[len(a):]))
D,N=build()
def obs(u,v):return v,v*v-2**32*u
def ev(t,x,y):return sum(c*x**i*y**j for (i,j),c in t.items())
def residue(t,x,y,p):return sum((c%p)*pow(x,i,p)*pow(y,j,p) for (i,j),c in t.items())%p
M=factorial(16)*2**16

def lean_data():
 def tab(s):return ',\n  '.join('(%d,%d,%d)'%(i,j,a) for (i,j),a in s.items())
 return f"""import PairRecipe
namespace Window.FixedPair
open Window.Turn

-- Generated proposals. PairIdentity checks the two exact polynomial identities.
def excess : Tape := {R}

def den : Terms := [
  {tab(D)}]

def num : Terms := [
  {tab(N)}]

end Window.FixedPair
"""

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
    return p,h
def val(poly,n):
    r=0
    for a in poly[::-1]:r=r*(2*n-13)+a
    return r

def ways(n):
    return sum(comb(n,j) for j in range(17))

def readings(n):
    return val(P,n),val(H,n)

def target(b):
    a=M<<b
    return a,isqrt(a<<32)+1

def hom(t,x,y):
    return sum(c*x**i*y**(len(t)-1-i) for i,c in enumerate(t))

def inverse(a,v):
    u,w=obs(a,v)
    d,x=ev(D,u,w),ev(N,u,w)
    return d,x

def defect(a,v):
    d,x=inverse(a,v)
    return gcd(hom(P,x,d)-a*d**16,hom(H,x,d)-v*d**8)

def valuation(g):
    assert g
    t=0
    while g%17==0:
        g//=17
        t+=1
    return t

def tie(a,v):
    return valuation(gcd(*inverse(a,v))) if a%17==15 and v%17==2 else 0

def check_pair():
    assert polynomials()==(P,H)
    assert lean_data().strip()==(BASE/'PairData.lean').read_text().strip()
    assert (len(D),len(N),len(R))==(22,23,8)
    for i,j in product(range(29), repeat=2):
        assert residue(D,i,j,29) or residue(N,i,j,29)
    for n in range(-100,201):
        a,v=readings(n)
        if n>=0:assert a==M*ways(n)
        d,x=inverse(a,v)
        assert d%29 and x==(2*n-13)*d and not defect(a,v)
    assert ways(33)==1<<32 and defect(*target(32))
    print('Rebuilt both tapes, the 44 by 45 system and PairData.lean. Tested all 841 cells modulo 29 and 301 centres.')

def signature(n,m):
    a,v=readings(n)
    return a%m,v%m

def twins(maxd):
    x,y,m=1,9,17
    for _ in range(maxd):
        assert x%17==1 and y%17==9 and signature(x,m)==signature(y,m)
        yield x,y,m
        u={signature(x+i*m,17*m):x+i*m for i in range(17)}
        w={signature(y+i*m,17*m):y+i*m for i in range(17)}
        assert len(u)==len(w)==17
        key,=u.keys() & w.keys()
        x,y,m=u[key],w[key],17*m

def examples():
    rows=[]
    for depth,(x,y,m) in enumerate(twins(101)):
        start=(x+m//17)%m if depth else 0
        n=start+m*((17-start)*pow(m,-1,23)%23+23)
        a,v=readings(n)
        assert a==M*ways(n) and ways(n)%23==17 and 17 not in {pow(2,i,23) for i in range(11)}
        assert tie(a,v)==depth and n%m not in (x,y)
        if depth:assert n%(m//17)==x%(m//17)
        assert signature(n,m)!=signature(x,m)
        rows.append(dict(n=str(n),x=str(x),y=str(y),r=str(n%m),q=str(m)))
    print('101 genuine rows. At every depth 0 through 100, checked the last tie, the next digit and a non-power modulo 23.')
    return rows

def trace(b,limit=6):
    a,v=target(b)
    m=1
    live=[0]
    result=[]
    for _ in range(limit):
        live=sorted(n for r in live for i in range(17) if
                    signature(n:=r+i*m,17*m)==(a%(17*m),v%(17*m)))
        m*=17
        result.append(live)
        if not live:break
    return result

def screens():
    records=[]
    for b in [72761,17,91,32,306,441,518]:
        a,v=target(b)
        t=valuation(gcd(*inverse(a,v)))
        z=tie(a,v)
        live=trace(b)
        assert sum(len(r)==2 for r in live)==z and not live[-1]
        if b<=1000:
            residual=defect(a,v)
            assert residual!=0 and residual%(17**(len(live)-1))==0
        if b==72761:assert live==[[1,9],[43,52],[43],[]]
        if b==91:assert t>=1 and z==0 and (a%17,v%17)==(9,9)
        records.append(dict(b=b,t=t,z=z,a=a%17,v=v%17,live=live))
        print('Exponent',b,'pair',(a%17,v%17),'unguarded',t,'last tie',z,'live',live)
    counts=Counter()
    # Separate direct table and screened polynomial test. One more digit than the largest observed tie.
    tab=[{}]
    for depth in range(1,4):
        m=17**depth
        tab.append(Counter(signature(n,m) for n in range(m)))
    for b in range(1,8193):
        a,v=target(b)
        direct=[tab[d][a%17**d,v%17**d] for d in range(1,4)]
        z=tie(a,v)
        assert z<3 and all((k==2)==(i<=z) for i,k in enumerate(direct,1))
        assert direct==sorted(direct,reverse=True)
        counts[z]+=1
    print('Direct census, exponent 1 through 8192 by exact tie depth',dict(counts))
    return records,counts

def plans():
    result=[]
    for rounds in range(1,8):
        for t in range(101):
            q,r=divmod(t,rounds)
            sizes=[q+1]*r+[q]*(rounds-r)
            cap=prod(1+s for s in sizes)
            if cap>=101:break
        peaks=[]
        for h in range(101):
            a=0;asked=0
            for i,b in enumerate(sizes):
                c=prod(1+s for s in sizes[i+1:])
                tests=[j for j in range(a+c-1,100,c)][:b]
                a+=sum(j<h for j in tests)*c
                asked+=len(tests)
                assert a<=h<min(101,a+c)
            assert a==h
            peaks.append(asked)
        assert max(peaks)==t
        result.append(dict(rounds=rounds,t=t,b=sizes,cap=cap))
    assert [z['t'] for z in result]==[100,19,12,9,8,8,7]
    assert 3*2**5==96
    print('All 707 schedules and their worst-case costs reproduced.')
    return result

def main():
    check_pair()
    rows=examples()
    records,counts=screens()
    data=dict(rows=rows,powers=records,census=counts,plans=plans())
    raw=(json.dumps(data,indent=1)+'\n').encode()
    dest=BASE/'cells.json'
    if not dest.is_file():
        with dest.open('xb') as f:f.write(raw)
    assert dest.read_bytes()==raw
    print('PASS cells.json',len(raw))

if __name__=='__main__':main()
