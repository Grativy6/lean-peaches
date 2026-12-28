"""Check the actual wall times via interval determinants. Audit all subsets."""
from math import isqrt
from fractions import Fraction as R
from kernel import ROOT,require
import json
X=(1117906717836720,938082390840,220085019)
Y=(-114726784278288,652213807728,-119305347)
D=(1324473818080,-620267928,-988036)
T=10**48
def val(p,t):return p[0]+p[1]*t+p[2]*t*t
def pos(c,t):return val(c,t)/val(D,t)
def crossing(p,j,k,den):
    a,b,c=[2*k*v-(2*j+1)*d for v,d in zip(p,D)]
    w=(-b*den+isqrt((b*b-4*a*c)*den**2))//(2*c)
    def gap(t):return a*den*den+b*t*den+c*t*t
    if gap(w)>0:w-=1
    require(gap(w)<0<gap(w+1),'crossing bracket')
    return w
def events(n,den=T):
    k=10**n;ret=[]
    for name,p in [('x',X),('y',Y)]:
        lo=round(pos(p,R(0))*k)
        hi=round(pos(p,R(1))*k)
        for j in range(lo,hi):
            w=crossing(p,j,k,den)
            ret.append((w,name,j))
    ret.sort()
    require(all(a[0]+1<b[0] for a,b in zip(ret,ret[1:])),'coincident time brackets')
    return ret
from functools import cache
from itertools import combinations
from math import comb
S=events(1)
def symbols():return ''.join(p for _,p,_ in S)
def enough(a,b):return a>=3 and b>=3 and a+b>=8
def classify(mask):
    b=sum((mask>>i)&1 for i,p in enumerate(symbols())if p=='y')
    a=mask.bit_count()-b
    return sum(comb(a,j)*comb(b,8-j)for j in range(3,6))
def matrix_row(t,name,j):
    # Candidate coefficient increments. Denominator constant held fixed.
    def scale(a,b,r):return (min(a*r,b*r),max(a*r,b*r))
    z=[(0,0)]*3
    s=[(T*T,T*T),(t*T,(t+1)*T),(t*t,(t+1)**2)]
    v=[scale(a,b,20)for a,b in s]
    return (v+z if name=='x'else z+v)+[scale(a,b,-2*j-1)for a,b in s[1:]]
rows=[matrix_row(*s)for s in S]
@cache
def det(indices):
    # Last-column Laplace expansion. Each matrix entry scaled by T squared.
    if not indices:return 1,1
    m=len(indices)-1
    lo=hi=0
    for j,i in enumerate(indices):
        a,b=rows[i][m]
        if not a and not b:continue
        u,v=det(indices[:j]+indices[j+1:])
        prod=a*u,a*v,b*u,b*v
        if (j+m)%2:lo-=max(prod);hi-=min(prod)
        else:lo+=min(prod);hi+=max(prod)
    return lo,hi
def check():
    shown=[dict(t=str(t),axis=a,index=j)for t,a,j in S]
    require(shown==json.loads((ROOT/'examples/times.json').read_text()),'events')
    require(symbols().count('x')==11 and symbols().count('y')==4,'histogram')
    good=set();split={}
    for group in combinations(range(15),8):
        a=sum(S[j][1]=='x'for j in group)
        l,h=det(group)
        if not (l<=0<=h):good.add(sum(1<<j for j in group))
        require(enough(a,8-a)==(l>0 or h<0),'rank certificate')
        split[a]=split.get(a,0)+1
    require(len(good)==2178,'eight totals')
    print('PASS exact event brackets at denominator 10^48. Counts by x',split)
    print('PASS 2178 strict eight-row minors. This interval test alone gives no singularity certificate for the others.')
    # Count every successful 8-subset inside every mask by subset summation.
    count=[int(i in good)for i in range(1<<15)]
    for j in range(15):
        for i in range(1<<15):
            if i>>j&1:count[i]+=count[i^(1<<j)]
    sizes=[0]*16;damage=[0]*16
    for mask,n in enumerate(count):
        require(n==classify(mask),'subsets')
        if n:
            sizes[mask.bit_count()]+=1
            loss=sum(count[mask^(1<<i)]==0 for i in range(15)if mask>>i&1)
            if not loss:damage[mask.bit_count()]+=1
    print('PASS',sum(sizes),'winning selections by size',sizes)
    print('PASS',sum(damage),'still winning after any one erasure by size',damage)
    print('PASS all 32768 selections, including the empty record. Negative direction supplied by WhichEight.exact_law.')
if __name__=='__main__':check()
