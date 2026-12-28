"""Event times and exact one-sided bounds on four linear functionals."""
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
P,Q=[[v-m*d for v,d in zip(p,D)]for p,m in [(X,844),(Y,-87)]]
A=(3836648,110346489,-89375)
B=(37934910,45110760,-84490)
H=(100000000,-200000,150)
pick=[0,5,10,14,2,6,9,12]
def crossing(U,V,w):
    a,b,c=[20*x-w*d for x,d in zip(U,V)]
    t=(-b*T+isqrt((b*b-4*a*c)*T*T))//(2*c)
    def gap(j):return a*T*T+b*j*T+c*j*j
    if gap(t)>0:t-=1
    require(0<t<t+1<T and gap(t)<0<gap(t+1),'crossing bracket')
    return t
def stamp(t,n):
    a=(2*t*10**n+T)//(2*T)
    require(2*10**n*(t+1)<(2*a+1)*T and (2*a-1)*T<2*t*10**n,'strict time cell')
    return a
def events():
    s=[]
    for axis,start,end,x,p in [('x',1,22,P,A),('y',9,16,Q,B)]:
        for w in range(start,end,2):
            t=crossing(x,D,w);b=crossing(p,H,w)
            j=stamp(t,8);floor=t*2000000000//T
            s.append(dict(axis=axis,wall=w,parent=str(t),rival=str(b),before=min(20*j-10,floor-2),
                after=max(20*j+10,floor+3)))
    return sorted(s,key=lambda q:int(q['parent']))
def solve(mat):
    b=[list(map(R,r))for r in mat]
    for j in range(len(b)):
        i=next(i for i in range(j,len(b))if b[i][j])
        b[j],b[i]=b[i],b[j]
        u=b[j][j];b[j]=[x/u for x in b[j]]
        for i in range(len(b)):
            if b[i][j]and i!=j:
                u=b[i][j];b[i]=[x-y*u for x,y in zip(b[i],b[j])]
    return [r[-1]for r in b]
def row(e,after):
    t=R(e['after' if after else 'before'],2000000000)
    l=[1,t,t*t]
    a=l+[0]*3 if e['axis']=='x'else [0]*3+l
    return [v*(1 if after else -1) for v in [20*r for r in a]+[-e['wall']*r for r in l]]
def bound(ev,signs,target):
    # Signed rows applied to [P,Q,H] are nonnegative. Eliminate every column but H(0).
    cols=list(zip(*(row(ev[j],c=='1')for j,c in zip(pick,signs))))
    mask=[i for i in range(9)if i!=6]
    w=solve([list(cols[i])+[-target[i]]for i in mask])
    require(min(w)>0,'signs')
    v=[target[i]+sum(a*b for a,b in zip(w,c))for i,c in enumerate(cols)]
    require(all(v[i]==0 for i in mask)and v[6]<0,'strict functional')
    return v[6]
def form(t,direction):
    return [a*b*direction for a in [-40903,100000,-36372]for b in [1,t,t*t]]
def verify():
    ev=events()
    require(json.loads((ROOT/'examples/windows.json').read_text())==ev,'displayed times')
    for side in ['parent','rival']:
        ts=[int(r[side])for r in ev]
        require(all(a+1<b for a,b in zip(ts,ts[1:])),'event order')
    vals=[]
    for n in range(25):
        dif=[j for j,e in enumerate(ev)if stamp(int(e['parent']),n)!=stamp(int(e['rival']),n)]
        require(bool(dif)==(n>=8),'separation')
        vals.append(len(dif))
    print('PASS exact timestamp brackets at 10^48. Distinct displayed times between parent and fixed ellipse at each precision 0..24:',vals)
    for j in pick:
        e=ev[j];t=int(e['parent'])
        k=stamp(t,8)
        require(e['before']<=20*k-10 and e['after']>=20*k+10,'8')
        require((e['before']+2)*T<t*2000000000 and (t+1)*2000000000<(e['after']-2)*T,'9+')
    for name,signs,f in [('W(0)','10100101',form(0,1)),('-W(1/2)','10100101',form(R(1,2),-1)),
                         ('W(1)','10110100',form(1,1)),('H(2000)','01010101',[0]*6+[1,2000,4000000])]:
        u=bound(ev,signs,f)
        print('PASS',name,'<= H(0) times',u)
    for name,(m,n,d),s in [('parent',(P,Q,D),1),('rival',(A,B,H),-1)]:
        vol=sum(m[i]*(n[(i+1)%3]*d[(i+2)%3]-n[(i+2)%3]*d[(i+1)%3])for i in range(3))
        disc=d[1]**2-4*d[0]*d[2]
        require(vol!=0 and disc*s>0,'type')
        print('PASS',name,'nonzero volume',vol,'discriminant of denominator',disc)
    print('All competitors and unbounded clock precision are handled by the formal proof.')
if __name__=='__main__':verify()
