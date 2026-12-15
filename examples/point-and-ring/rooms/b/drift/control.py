"""Independent controls in physical time and on finite paths.
The continuum cutoff is checked separately by certificate.py.
"""
from itertools import product
from math import exp, sin, cos, sqrt, pi, degrees, acos
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"shared"))
from physical_check import evaluate


def check(test,what):
    if not test:
        raise ArithmeticError(what)


def propagated(times,errors,reports,T,prior,w):
    a,b=reports[0]-errors[0],reports[0]+errors[0]
    for i in range(1,len(times)):
        gap=w*(times[i]-times[i-1])
        a,b=max(a-gap,reports[i]-errors[i]),min(b+gap,reports[i]+errors[i])
        if b<a:
            return None
    a,b=max(-prior,a-w*(T-times[-1])),min(prior,b+w*(T-times[-1]))
    return None if b<a else (a,b)


def histories():
    times=[0,1,3]
    errors=[1,2,1]
    total=ok=0
    for y in product(range(-5,6),repeat=3):
        total+=1
        seen=set()
        for a in range(y[0]-1,y[0]+2):
            for b in range(y[1]-2,y[1]+3):
                if abs(a-b)>1:
                    continue
                for c in range(y[2]-1,y[2]+2):
                    if abs(b-c)>2:
                        continue
                    for d in range(-3,4):
                        if abs(d-c)<=1:
                            seen.add(d)
        state=propagated(times,errors,y,4,3,1)
        encoded=set() if state is None else set(range(state[0],state[1]+1))
        check(encoded==seen,y)
        if seen:
            ok+=1
            low=max([-3]+[r-e-(4-t) for r,e,t in zip(y,errors,times)])
            high=min([3]+[r+e+(4-t) for r,e,t in zip(y,errors,times)])
            check((low,high)==state and high-low<=4,"exact projections")
    print("integer histories",total,"consistent",ok,"contradictory",total-ok)
    for y in [[0,0],[-3,3]]:
        # One integer unit is half a degree. Half a time step is one tick.
        s=propagated([0,1],[2,3],y,2,12,1)
        check(s==((-4,4) if y[0]==0 else (-1,1)),s)
        d=pi*(s[1]-s[0])/720
        print("reports in half-degrees",y,"endpoint in half-degrees",s,
              "wave price for unit signal and noise",round(16/(cos(4*d)-sin(4*d))**2,8))


def solve(f,a,b):
    fa=f(a)
    check(fa*f(b)<0,"bracket")
    for _ in range(50):
        m=(a+b)/2
        if fa*f(m)>0:
            a=m
        else:
            b=m
    return (a+b)/2


def maximize(f,a,b):
    for _ in range(60):
        l=(2*a+b)/3
        r=(a+2*b)/3
        if f(l)<f(r):
            a=l
        else:
            b=r
    return (a+b)/2


def physical(n):
    def charge(t):
        return evaluate(2.,2.,.5,1.,5.,t,n)[0]
    T=.75
    B,weight,_=evaluate(2.,2.,.5,1.,5.,T,n)
    U=sqrt(weight/B)
    m=lambda d:cos(4*d)-sin(4*d)
    # Direct minimization of the contemporaneous bill over a dial setting.
    fee=lambda d:(.009/d)**2+(.003/U/m(d))**2
    fresh=maximize(lambda d:-fee(d),0,pi/16)
    old=(.003/U/m(6.8*pi/180))**2
    def window(s,w):
        R=charge(s)
        W=B-R*exp(-1.25*(T-s))
        raw=.009/sqrt(R)+w*(T-s)
        return U*sqrt(W)*m(raw)/.003
    def allowed(s):
        R=charge(s)
        W=B-R*exp(-1.25*(T-s))
        d=(acos(.003/U/sqrt(2*W))-pi/4)/4
        return (d-.009/sqrt(R))/(T-s)
    s=maximize(allowed,.15,.4)
    cutoff=allowed(s)
    check(.01371517719<cutoff<.01371517720 and .26349627<s<.26349631,"independent cutoff")
    early=solve(lambda x:window(x,.01)-1,.15,.26)
    late=solve(lambda x:window(x,.01)-1,.26,.4)
    W=B-.01*exp(-.625)
    check(.01<charge(.25) and W>(.003/U/m(.095))**2,"early")
    check(min(old,fee(fresh))>B,"simultaneous")
    print("panels",n,"charge at T",f"{B:.14f}","after early",f"{W:.14f}")
    print("best fresh bill",f"{fee(fresh):.12f}","old bill",f"{old:.12f}")
    print("drift cutoff",f"{cutoff:.12f}","degrees",f"{degrees(cutoff):.9f}",
          "boundary time",f"{s:.10f}")
    print("spend-all window at drift .01",f"{early:.10f}",f"{late:.10f}")


if __name__=="__main__":
    histories()
    physical(8)
    physical(16)
