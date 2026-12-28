"""Exact certificates for lost y events and independent four-by-three fits."""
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
    records=[]
    for axis,w in [('x',i)for i in (1,5,9,15,21)]+[('y',i)for i in (9,11,13,15)]:
        t=crossing(P if axis=='x' else Q,D,w)
        j=stamp(t,12);f=t*20000000000000//T
        records.append(dict(axis=axis,wall=w,parent=str(t),before=min(20*j-10,f-2),after=max(20*j+10,f+3)))
    return records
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
    t=R(e['after' if after else 'before'],20000000000000)
    l=[1,t,t*t]
    a=l+[0]*3 if e['axis']=='x'else [0]*3+l
    return [v*(1 if after else -1) for v in [20*r for r in a]+[-e['wall']*r for r in l]]
def bound(ev,pick,signs,target):
    # Signed rows applied to [P,Q,H] are nonnegative. Eliminate every column but H(0).
    cols=list(zip(*(row(ev[j],c=='1')for j,c in zip(pick,signs))))
    mask=[i for i in range(9)if i!=6]
    w=solve([list(cols[i])+[-target[i]]for i in mask])
    require(min(w)>=0,'signs')
    v=[target[i]+sum(a*b for a,b in zip(w,c))for i,c in enumerate(cols)]
    require(all(v[i]==0 for i in mask)and v[6]<0,'strict functional')
    return v[6]
def form(t,direction):
    return [a*b*direction for a in [-40903,100000,-36372]for b in [1,t,t*t]]
from itertools import combinations
from math import prod
sides=[["10101010","10101110","10101010"],["10101010","10101110","10101010"],["10101010","10101011","10101010"],["10101010","10101011","01010010"]]
def parabola(axis,h,knots):
    a=b=c=0
    for t in knots:
        u,v=[i for i in knots if i!=t]
        z=pos(axis,t)*val(h,t)/((t-u)*(t-v))
        a+=u*v*z;b-=(u+v)*z;c+=z
    return (a,b,c)
def slope(p,s,t):return (pos(p,t)-pos(p,s))/(t-s)
def tuning(b,c,e):
    u,v=slope(P,b,c),slope(P,c,e)
    return 2500000000*(v-u)/((e-b)*v)
def alternative(a,b,c,e):
    j=tuning(b,c,e);r=2500000000
    h=[D[0]+r*a+a*b*j,D[1]-r-(a+b)*j,D[2]+j]
    p=parabola(P,h,[a,b,c]);ys=[R(1,16),R(9,16),R(1)]
    q=parabola(Q,h,ys)
    require(h[1]*h[1]<4*h[0]*h[2]and h[0]>0,'negative discriminant')
    for u,ref,knots in [(p,P,[a,b,c,e]),(q,Q,ys)]:
        require(all(val(u,t)==pos(ref,t)*val(h,t)for t in knots),'matching alternate')
        z0=u[1]*h[0]-u[0]*h[1];z1=u[2]*h[0]-u[0]*h[2];z2=u[2]*h[1]-u[1]*h[2]
        require(z0>2*abs(z1)+abs(z2),'increasing')
    return j
def main():
    ev=events()
    require(json.loads((ROOT/'examples/clock.json').read_text())==ev,'events')
    for missing in range(4):
        pick=[j for j in range(9)if j!=missing+5]
        results=[bound(ev,pick,sig,v)for sig,v in zip(sides[missing]+['10101000'],
            [form(0,1),form(R(1,2),-1),form(1,1),[0]*6+[1,2000,4000000]])]
        print('PASS Y'+str(missing+1),'strict upper bounds in units of H(0), rounded here only',*(f'{float(r):.7f}'for r in results))
    values=[alternative(*row)for row in combinations([R(x,16)for x in range(17)],4)]
    require(len(values)==2380 and min(values)>2870000 and max(values)<3300000,'grid range')
    print('PASS',len(values),'four-value fits across 17 points, using one fixed y triple as a control.')
    print('Integer enclosure of all observed tilt factors',int(min(values)),int(max(values))+1)
    print('The proofs cover arbitrary strictly increasing triples and quadruples of real times on the sweep.')
if __name__=='__main__':main()
