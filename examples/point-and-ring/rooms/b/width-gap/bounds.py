"""Price of a finite real exponential sum, and an independent upper example.
All pass/fail comparisons are integer or outward interval comparisons.
"""
import sys
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"outer"))
from arith import I,exp,pi,require


def contour():
    B=4700
    m=4601
    h=I(B)/(B-m)
    # Integral of -log(x) times the upper Taylor polynomial on [0,1].
    logloss=sum(Q((-1)**n,factorial(n)*(n+1)**2) for n in range(5))
    require(logloss<Q(4,5),"log integral")
    log1,log2=I("9.842"),I("5.982")
    require(exp(log1)>4*B and exp(log2)>4*(B-m),"logs")
    core=B/pi
    cross=(log1+I(".8")+I(1)/(4*B)+h*(log2+I(".8")+I(1)/(4*(B-m))))/pi**2
    rays=(1+h+(1+h**2)/(2*B))/(2*pi**2)
    print("squared contribution upper bounds for",m,"terms, cutoff",B)
    print("vertical",core.show(9),"mixed",cross.show(9),"horizontal",rays.show(9))
    require(core+cross+rays<I("1532.24"),"evaluation constant")
    print("evaluation price upper",(core+cross+rays).show(10))


def split():
    radius=15000
    y=1024
    # Gaussian tails. For the remote kernel use r exp(-r²/128)/2;
    # use a very coarse exponential bound even at r=15000.
    tiny=I("1e-16")
    require(exp(-I(60))*radius/2<tiny and radius**2>128*60,"remote left")
    require(2*exp(-I("56.25"))<tiny,"center right")
    inflation=1/(1-2*I(y)/(radius**2))
    require(inflation<I("1.00001"),"shift")
    rate=I("21.747")*I(".000030")
    require(8*exp(I(1))<I("21.747"),"normalization")
    height=(rate*(I(".17")+I("1532.24")*I("1.00001"))).sqrt()+2*tiny*rate.sqrt()
    require(height<I(".9999"),"disjoint charges")
    require(radius*exp(-I(60))<tiny,"reference")
    print("shift inflation upper",inflation.show(12))
    print("joint errors upper",height.show(12))


def laguerre(m,x):
    # p=j! L_j(x), S=(j!)² sum_{i=0}^j L_i(x)².
    previous,p,S=0,1,1
    for j in range(1,m):
        previous,p=p,(2*j-1-x)*p-(j-1)**2*previous
        S=j*j*S+p*p
    # Independent check via adjacent polynomials at orders m-1 and m.
    w=(2*m-1-x)*p-(m-1)**2*previous
    require(x*S==((w-m*p)**2+x*w*p),"diagonal sum identity")
    return S,factorial(m-1)**2


def exponential(x):
    # At N=2x the next ratio and all later ratios are < 1/2.
    # Bracket N! e^x, including an upper bound on the entire tail.
    lo,term=1,1
    for j in range(1,2*x+1):
        term*=x
        lo=j*lo+term
    return lo,lo+term,factorial(2*x)


def upper():
    m=4815
    x=9632
    num,den=laguerre(m,x)
    lo,hi,denexp=exponential(x)
    value=I(Q(x*num*denexp,den*hi),Q(x*num*denexp,den*lo))
    require(value>I("1532.82"),"limiting price")
    print("Laguerre count",m,"x",x,"squared value per norm",value.show(12))
    z=I(".99999000001")
    extra=I(".0000299998")
    price=I("1532.818")
    keep=I("1.00001")-z*z-extra
    gap=(8*exp(I(1))*extra*price).sqrt()-z
    require(z>I(".99999") and keep>0 and gap>0 and value>price,
            "strict physical room")
    print("limiting pressure slack",keep.show(14))
    print("limiting far advantage lower",gap.show(12))


if __name__=="__main__":
    contour()
    split()
    upper()
