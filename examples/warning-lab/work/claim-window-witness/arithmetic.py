"""Numerical cross-checks for the two price formulas, constructive cutoffs,
the near and far overlap and the displayed data. No network or Lean dependency.
"""
from math import isqrt
from pathlib import Path
import json

def need(p,note):
    if not p:raise ValueError(note)

def constants(k):
    return k*(k.bit_length()+1),2*k.bit_length()+3

def charge(k,e,u):
    cost,C=constants(k)
    X=(e+1)*k*(u+3+C*k)
    Y=(e+1)*k*C*(k+1)
    return (X+Y+isqrt(4*X*Y))//(2*e)+1

def check(k,e,u,a):
    c,C=constants(k)
    p=2*e*a-(e+1)*k*(u+3+C)
    A=(e+1)*(u+3)+2*e*a
    good=p>0 and p*p>4*A*(e+1)*C*k*k
    need(good==(charge(k,e,u)<=a),(k,e,u,a))
    if not good:return 0
    q=2*A
    D=(k*q+p)*(p*(u+3)+C*k*q)
    E=2*k*q+4
    offset=E+a*(k-1)
    margin=2*a*p*(q-p)-D
    speed=e*margin-D
    need(speed>0,'speed')
    N=(D*(offset+margin)+margin*(E+c))//speed+1
    for v in [N,N+1,7*N+42]:
        t=(v+offset)//margin+1
        m=2*q*p*t
        j=2*p*p*t
        d=p*(k*q+p)*t-1
        L=k*q*(C*(k*q+p)*t+2)+1
        need(2*(d+1)==k*m+j and d<(k-1)*m,'dimensions')
        need(k*m*(C*(d+1)+2)<j*L,'volume')
        base=d*(u+3)+L+3
        need(base+c<=e*v and base+v<=a*(m-j-k+1),'payment')
    return N

def prices():
    samples=0
    for k in [3,4,5,7,14,16,18,20,46,73,512]:
        for e in [2,k//2+1,k-1]:
            for u in list(range(40))+[128,1024,43105,311380,1048576,10**50]:
                b=charge(k,e,u)
                for a in (0,b-1,b,2*b+1):
                    check(k,e,u,a)
                    samples+=1
    need(check(16,15,43105,424320)==0,'equality')
    v=check(16,15,43105,424321)
    print('PASS',samples,'price and scale tests. First-payment sufficient cutoff for the equality example',v)
    for e,s,U in [(15,9,311380),(15,10,34952),(9,10,63488)]:
        need(charge(16,e,U-1)>s*(U-1) and charge(16,e,U)<=s*U,(e,s,U))

def intervals():
    chain=[[10,11,11,88,101993,205663],[11,13,12,96,121249,244327],[13,17,14,112,164753,331639],[17,27,19,152,302633,608463],[27,48,30,241,377761,760588],[48,91,53,428,473100,956049],[91,173,100,816,499906,1020217],[173,303,187,1556,496452,1034921],[303,438,316,2711,484415,1047454]]
    start=10
    for low,high,m,d,L,h in chain:
        need(low==start and low<high,'interval')
        start=high
        need(16*m*(L+13*(d+1)+2)<2*L*(d+1),'box')
        need(16*m*(L-1+13*(d+1)+2)>=2*(L-1)*(d+1),'list width')
        need(d+2*(L+1)+2*d*(d.bit_length()+2)+3==h<=1048572,'size')
        need(d<15*m and 3*d+L+3<=1048572 and d+1<=9*low and d+1+high<=10*(m-1),'pay')
    need(start>=384,'join')
    for u in (1048572,1048573,10**10):
        for t in (6,7,8,100,10**12):
            for v in [64*t*u,64*(t+1)*u-1]:
                b=513*t*(u+3)+3428893*t+v+2
                need(b<=10*v and b<=10*u*(62*t-17),'scale')
    print('PASS nine overlapping fixed comparisons and 30 limits on distant pairs')

def finite():
    data=json.loads(Path(__file__).with_name('runs.json').read_bytes())
    allrows=0
    for i,z in enumerate(data):
        need(z['i']==i and z['top']==max(j+1 for j,m in enumerate(z['counts']) if m),'runs')
        for p in z['sites']:
            need(p['last']%16==i and p['below'][0]=='1' and p['above'][-1]=='1','excerpt')
            need(charge(16,15,p['u'])>p['u']+z['top']+1,'budget')
            allrows+=1
    need(data[1]['sites'][0]['last']==33,'row')
    print('PASS',allrows,'longest-run positions across the sixteen endings')

if __name__=='__main__':
    prices()
    intervals()
    finite()
