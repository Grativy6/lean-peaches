"""Independent checks for seven events and exact quadratic interpolation."""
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
from itertools import combinations
from math import prod,gcd,lcm
THRESHOLDS=[('x',i) for i in (1,9,21)]+[('y',i) for i in (9,11,13,15)]
def times():
    out=[]
    for axis,w in THRESHOLDS:
        t=crossing(P if axis=='x'else Q,D,w)
        j=stamp(t,8);f=t*2000000000//T
        out.append((axis,w,j,min(20*j-10,f-2),max(20*j+10,f+3)))
    return out
def alternating(ev):
    u=[R(row[3+i%2],2000000000)for i,row in enumerate(ev[3:])]
    y=[R(row[1],20) for row in ev[3:]]
    weights=[1/prod(t-s for s in u if s!=t) for t in u]
    require(all(sum(x*t**i for x,t in zip(weights,u))==0 for i in range(3)),'elimination')
    coeff=[sum(x*v*t**i for x,v,t in zip(weights,y,u))for i in range(3)]
    den=lcm(*(x.denominator for x in coeff))
    terms=[int(x*den)for x in coeff];d=gcd(*terms)
    a,b,c=[v//d for v in terms]
    require(a*c>b*b and c>0,'strict discriminant')
    print('PASS scaled coefficients',a,b,c)
    print('PASS AC-B^2 =',a*c-b*b)
def slopes(p,den):
    v=[pos(p,R(i,den))for i in range(den+1)]
    return {(i,j):(v[j]-v[i])*den/(j-i)for i,j in combinations(range(den+1),2)}
def trial(p,den):
    s=slopes(p,den)
    pairs=[]
    for i,j,k in combinations(range(den+1),3):
        a,b,c=[R(z,den) for z in (i,j,k)]
        # Lagrange basis, independently of the formal Newton formula.
        nodes=[a,b,c];l=m=n=0
        for t in nodes:
            u,v=[z for z in nodes if z!=t]
            h=pos(p,t)/((t-u)*(t-v))
            l+=h*u*v;m-=h*(u+v);n+=h
        require(all(val((l,m,n),t)==pos(p,t)for t in nodes),'interpolation')
        require(m>0 and m+2*n>0 and n==(s[j,k]-s[i,j])/(c-a),'derivative')
        pairs.append((m,n))
    return pairs
def main():
    grid=times()
    require(grid==[tuple(z)for z in json.loads((ROOT/'examples/seven.json').read_text())],'selected events')
    alternating(grid)
    ax,ay=trial(P,16),trial(Q,16)
    require(len(ax)==len(ay)==680,'all triples')
    # The sign of m_x n_y - n_x m_y reduces to one comparison of slopes.
    require(min(n/m for m,n in ax)>max(n/m for m,n in ay),'regular')
    print('PASS 680 triples per coordinate and all 462400 x/y pairs on the 17-point grid. Each gives a proper increasing parabola.')
    print('The formal proof removes the grid restriction.')
if __name__=='__main__':main()
