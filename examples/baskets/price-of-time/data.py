"""An exact-rational audit of synchronized decimal crossings."""
from math import isqrt
from fractions import Fraction as R
from kernel import ROOT,require
import json
X=(1117906717836720,938082390840,220085019)
Y=(-114726784278288,652213807728,-119305347)
D=(1324473818080,-620267928,-988036)
T=10**21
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
def schedule():
    def choose(n):
        return [dict(t=str(t),axis=axis,index=j,proof=n==1 and ((axis=='x'and 8441<=j<=8445)or(axis=='y'and -866<=j<=-864)))
                for t,axis,j in events(n)]
    return [choose(0),choose(1)]
def nullvec():
    # Coefficients of X*(candidate denominator) - candidate X*D.
    a=[[R(X[i-j] if 0<=i-j<3 else 0)for j in range(3)]+
       [R(-D[i-j] if 0<=i-j<3 else 0)for j in range(3)] for i in range(5)]
    for col in range(5):
        n=next(i for i in range(col,5)if a[i][col])
        a[n],a[col]=a[col],a[n]
        p=a[col][col];a[col]=[x/p for x in a[col]]
        for i in range(5):
            if i!=col:a[i]=[v-a[i][col]*s for v,s in zip(a[i],a[col])]
    return [-r[-1] for r in a]+[R(1)]
def check():
    ds=schedule()
    require(json.loads((ROOT/'examples/events.json').read_text())==ds,'timing data')
    require(len(ds[0])==2 and len(ds[1])==15,'full crossings')
    require([sum(a['proof'] and a['axis']==c for a in ds[1])for c in ['x','y']]==[5,3],'selected')
    require(nullvec()==[R(x,X[2])for x in D+X],'normalization')
    print('PASS coefficient matrix has rank 5. Its one-dimensional kernel contains the true denominator and x numerator.')
    y,x=events(0)
    require(y[1]=='y'and x[1]=='x'and 3*(y[0]+1)<T<3*x[0],'separation')
    print('Integer visits. Time intervals [i/T,(i+1)/T], T=10^21')
    for e in [*ds[0],*ds[1]]:print(e['axis'],e['index'],e['t'],'selected' if e['proof']else '-')
    for n in range(1,30):
        k=10**n
        for p,l,num in [(X,8441,5),(Y,-866,3)]:
            w=[crossing(p,l*10**(n-1)+j,k,10**(n+20))for j in range(num)]
            require(w==sorted(set(w)) and min(w)>0 and max(w)<10**(n+20),'event order')
    print('PASS eight selected crossings at each decimal precision 1..29.')
    old=0;new=0
    for j in range(10001):
        t=R(j,10000)
        for p,wall,tick in [(X,R(1689,2),x[0]),(Y,R(-173,2),y[0])]:
            q=pos(p,t);pts=[wall+(t-R(w,T))/(4*(1+t*t))for w in [tick,tick+1]]
            require(all(round(v)==round(q) for v in pts),'integer alternative')
            old+=1;new+=all(round(10*v)!=round(10*q)for v in pts)
    print('PASS',old,'integer displays at grid times. At tenths',new,'already differ from this rival.')
    print('Only the formal statement covers all real times and every competing quadratic clock.')
if __name__=='__main__':check()
