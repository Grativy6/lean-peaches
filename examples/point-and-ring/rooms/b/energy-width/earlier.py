"""Sharper heat rescaling bound. Use the same elementary clearance checks."""
import ceiling
from joint import I,Q,exp,pi
from ceiling import R

N=1_875_000-35
a=Q(N)/R**2
tau=Q(1,50)
small=2*a*tau
norm=(1/(2*R*(4*pi*tau).sqrt())).sqrt()


def remainder(t):
    h=2*a*t
    assert 0<small<h<1
    exponent=(N/(1-h*h)-2*N)*(h-small)
    assert exponent<0
    charge=max(exponent,Q(-60))
    out=norm*exp(I(charge))
    print("time",t,"exponent bound",I(charge).show(6),"tail times 1e22",(out*10**22).show(7))
    return out


if __name__=="__main__":
    ceiling.a=a
    ceiling.N=N
    ceiling.remainder=remainder
    ceiling.check()
    assert N+35==1_875_000
    print("with one reserved pulse for exact energy",N+35)
