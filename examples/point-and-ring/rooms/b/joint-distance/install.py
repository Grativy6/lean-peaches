"""Enclosures for the 25,000-term installation in the nearest shell."""
from fractions import Fraction as Q
from math import factorial
from finite import I,pi,exp,require,E,tiny,K22
from bounds import R,U,theta,k,diag,eps

n=24960
B=25200
m=n+40


def contour():
    H=I(B)/(B-n)
    require(exp(I("11.53"))>4*B and exp(I("6.87"))>4*(B-n),"log bounds")
    total=B/pi+(I("12.53")+H*I("7.87")+(1+H+(1+H**2)/(2*B))/2)/pi**2
    require(total<I(".33")*n,"diagonal constant")
    print("contour subtotal upper",total.show(7))


def center():
    # A geometric majorant for coefficients from degree 40 onward.
    v=Q(9,8)
    edge=Q(6)*v**39/factorial(39)/(1-v/40)
    require(edge<Q("1e-30"),"central truncation")


def far():
    a=4*n/R**2
    tau=(1-a)/(1+a)
    x=2*n/(1-a*a)
    require(x<2*n+I(".01") and x>2*n,"turning point")
    require(x<4*I(n)*(n+1)/(2*n+1),"decay test")
    require(I(".33")/((x/n)*(1-x/(4*n)))<I(".34"),"polynomial bound")
    c=(1-tau)/tau*n/x
    ratio=tau**2*exp(I(3)/n)
    require(ratio<1,"tail ratio")
    # tau^(2n) <= exp(-4 n a), so combine the exponents first.
    factor=exp(2*n*a/(1-a*a)-4*n*a)
    sq=8*E*I(".68")/(1+a)**4*(1+2*c)**2*factor/(1-ratio)
    require(sq.sqrt()+I("1e-30")<I(".0026"),"whole projection")
    print("x",x.show(8),"tail ratio",ratio.show(9),"norm upper",sq.sqrt().show(12))


def transfer():
    t=I(".0026")
    beta=(1+eps)/(diag(R)+K22+I.raw(-2*tiny.b,0)-(1-I.raw(0,tiny.b))**2)
    h=U-R
    A=h/8-1/(2*R)-h/(4*R**2)-15/(R**4*h)
    low=(1/(2*R**2)+12/R**4)/h
    require(A>I(".0000174") and low<I(".0000053"),"log bounds")
    require(I(".0000174")/(1+I(".0000174"))>I(".0000173"),"linear")
    require(beta*k*R>I(".99") and beta*k*R<I("1.001"),"normalization")
    # ||L_(R+h)-L_R||^2 for h in [.0004,1], divided by h^2.
    coef=k*(1/(4*R)+(R+1)/4+I("1.01")/(R*h**2))
    require(coef<I(100)**2,"increment")
    require(1+24/R**2<I("1.01"),"cross correction")
    self_loss=beta*(t*t+2*t*I("1e-30"))
    inside=I("5e-10")-self_loss
    outside=(I(".99")*I(".000012")-beta*t*100)*h-2*self_loss-4*tiny
    require(inside>I("2e-10") and outside>I("2e-10"),"two small gaps")
    require(beta*diag(R)-self_loss-3*tiny>I(".98"),"target")
    require(1/(2*R)-I(".125")+1/(4*R**2)+15/R**4<I("-.124"),"larger gaps")
    require(exp(I("-.124"))<I(".884") and k*2*R<I(259)**2,"intermediate")
    require(beta*k*R*I(".884")+beta*t*259+4*tiny<I(".89"),"through 2R")
    require(theta<I(1) and theta>I(".9999") and theta*beta*t<I("8e-8"),"profile cost")
    require(2*R*exp(-I(60))<I("1e-20") and (2*R)**2>1600*60,"tail small")
    require(I(".16")*R**2/16>60 and R**2/2>60,"cut tail")
    require((8*E).sqrt()*(2*I(m).sqrt()*I("1e-7")+I("1e-15"))<I(".001"),"very far")
    print("target self loss upper",self_loss.show(15))
    print("increment coefficient upper",coef.sqrt().show(9))
    print("remaining interior and near exterior gaps lower",inside.show(15),outside.show(15))


if __name__=="__main__":
    contour()
    center()
    far()
    transfer()
