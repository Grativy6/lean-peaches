"""Rational enclosures for the drift cutoff in clock.md.
No approximate maximization is used by this check.
"""
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"outer"))
from arith import I,pi,exp,require

T=Q(3,4)
loss=Q(5,4)
sigma=Q(9,1000)
noise=Q(3,4000)
N=134
coef=[Q(1)]
for n in range(1,N+1):
    coef.append((4*coef[n-1]+loss*sum(j*coef[n-j] for j in range(1,n+1)))/n)


def bank(t):
    # x=v/(1+v). Integrate (1-x)^3 times the positive series, exactly.
    require(isinstance(t,Q) and 0<=t<=T,"time")
    a=t/(1+t)
    terms=[a**j for j in range(N+5)]
    lower=sum(coef[j]*sum((-1)**k*comb(3,k)*terms[j+k+1]/(j+k+1)
                          for k in range(4)) for j in range(N+1))
    r=Q(3,4)
    require(exp(4*r+loss*r/(1-r))<1000,"majorant")
    tail=a*1000*(a/r)**(N+1)
    return pi*exp(-4-loss*t)*I(lower,lower+tail)


def power(t):
    return pi*exp(-4/(1+t))/(1+t)**5


def trig(v,parity):
    # v=4d in [0,1]. The even number of retained alternating terms
    # makes the next term a positive error bound.
    require(v.a>=0 and v<1,"angle")
    p=sum((-1)**j*v**(2*j+parity)/factorial(2*j+parity) for j in range(14))
    return p+I(0,Q(1,factorial(28+parity)))


J=bank(T)
U=exp(-2/(1+T))/(2*(1+T)**2)
prior=pi*17/450
bound=16*noise**2/U**2


def calc(s,w):
    js=bank(s)
    P=power(s)
    discount=exp(-loss*(T-s))
    W=J-discount*js
    d=sigma/js.sqrt()+w*(T-s)
    u,v=trig(4*d,0),trig(4*d,1)
    require(u-v>0 and d<prior,"live interval")
    rate=P-loss*js
    ds=w+sigma*rate/(2*js*js.sqrt())
    score=W*(u-v)**2/bound
    slope=-discount*P/W+8*(v+u)/(u-v)*ds
    return score,slope,js,W,d


def example():
    js=bank(Q(1,4))
    debit=exp(-loss/2)/100
    W=J-debit
    m=trig(I(".38"),0)-trig(I(".38"),1)
    old=trig(4*prior,0)-trig(4*prior,1)
    price=bound/(m*m)
    keep=bound/(old*old)
    fresh_floor=8*sigma**2/(pi/16)**2
    require(js>I(".01") and W>price and J<keep and J<fresh_floor,"comparison")
    print("J(1/4)",js.show(13),"J(3/4)",J.show(13),"U",U.show(13))
    print("cost at wave time",debit.show(13),"remaining",W.show(13))
    print("wave threshold after early reference",price.show(13))
    print("old dial",keep.show(13),"simultaneous lower bound",fresh_floor.show(13))
    print("after drift radians",I(".095").show(4),"degrees",(I(".095")*180/pi).show(9))


def cutoff():
    lifetime=pi/256*(6-142*exp(-4))
    require(lifetime<I(".044") and I(".044")<(loss*sigma/(2*Q(".02")))**2,"early strategy")
    s=Q(".6")
    js=bank(s)
    W=J-exp(-loss*(T-s))*js
    require(W<bound and power(s)-loss*js>0,"exclude late times")
    require(exp(T/4)*T<1,"wave log slope")
    wL,wU=Q(".01371517719"),Q(".01371517720")
    a,b=Q(".26349627"),Q(".26349631")
    x=Q(".26349629")
    angle=I(wL,wU)
    require(calc(a,angle)[1]>0>calc(b,angle)[1],"peak bracket")
    low=calc(x,I(wL))
    high=calc(x,I(wU))
    err=max(abs(high[1].a),abs(high[1].b))
    require(low[0]>1,"feasible below")
    tangent=high[0]*exp(I.raw(0,err)*(b-a))
    require(tangent<1,"infeasible above")
    print("lower trial ratio",low[0].show(16))
    print("upper global ratio ceiling",tangent.show(16))
    print("drift cutoff rad/time",angle.show(11),"deg/time",(angle*180/pi).show(10))
    print("boundary reference time",I(a,b).show(8))
    print("boundary spend",I.raw(calc(a,angle)[2].a,calc(b,angle)[2].b).show(9))


if __name__=="__main__":
    example()
    cutoff()
