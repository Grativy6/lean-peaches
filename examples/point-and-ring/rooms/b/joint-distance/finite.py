"""Outward enclosures for the two joint count-radius exclusions.
The logarithms are upper estimates checked by exponentiating.
"""
import sys
from pathlib import Path
from math import factorial
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"remote-radius"))
from bounds import I,pi,exp,require,E,K22,diag,L,U,p,z,budget,tiny


def lower_zero():
    # On y/R² >= .998 + 1024/R², the shifted variable is >= .998.
    # The complementary tail decreases from radius L.
    h=I(".002")
    a=1-h
    power=(h*L-I(1024)/L)**2/16
    require(power>I(58) and power<I(60),"tail exponent")
    loss=exp(-power)
    norm=L*exp(-power/2)/2
    require(loss<I("1e-24") and norm<I("3e-9"),"discard")
    require(2*exp(-I("56.25"))<I("1e-16"),"center tail")
    print("omitted probability upper",loss.show(27),"norm upper",norm.show(14))
    return a,loss


def log_integral(b,c,log_upper):
    x=4*b*c
    require(exp(log_upper)>x,"log upper")
    return (log_upper+I(".8")+1/x)/c


def first():
    # R <= 36000, no more than 4817 terms in the difference.
    a,loss=lower_zero()
    B=4930
    c=a-I(4817)/B
    require(c>I(0),"contour")
    q=I(8*B**2)/36000**2/(1+(4*B/L**2)**2)
    # Integrate the even-order upper Taylor bound for exp(-q u²), 0<=u<=1.
    center=sum((-q)**j/(factorial(j)*(2*j+1)) for j in range(9))
    vertical=B/pi*(center+2*loss+loss**2)
    mixed=(log_integral(B,a,I("9.89"))+log_integral(B,c,I("6.03")))/pi**2
    horizontal=(1/a+1/c+(1/a**2+1/c**2)/(2*B))/(2*pi**2)
    total=vertical+mixed+horizontal
    result=(8*E*I(".000030")).sqrt()*((total+I(".17")).sqrt()+I("1e-8"))
    print("cutoff",B,"q",q.show(10))
    print("vertical, mixed, horizontal upper",*(t.show(9) for t in (vertical,mixed,horizontal)))
    print("sum upper",total.show(11),"joint speed error upper",result.show(12))
    require(total<I(1531) and result<I(".9996"),"through 36000")


def packet():
    B=20000
    D=128
    W=19200
    x=1000
    a=1-I(18001)/W
    loss=exp(-I((B-W)**2)/(2*D**2))
    low=loss/I(2*(B-W)).sqrt()
    high=exp(-a*x+I(x*x)/(2*D**2))
    side=loss*x/(D*(2*pi).sqrt())
    require(low+high+side<I("2e-8"),"on the span")
    require(I(B*B)/D**2>60,"packet normalization")
    norm=(pi.sqrt()*(1+exp(-I(60)))/(2*D)).sqrt()
    require(norm<I(".084"),"real packet norm")
    # The raw characteristic function is evaluated at X-1.
    u=4*B/L**2
    phase=2*u+B*u*u
    char=exp(-4*B*B/L**2)/(1+u*u)*(1-phase**2/2)
    damp=4*D*D/L**2*(1+12/L**2)
    signal=(8*E).sqrt()*(char-damp-2/L)
    require(signal>I(".0034"),"target packet response")
    # For either projected comparison to fail, p(1-eta)^2 <= g ||P Q||².
    sq=K22+diag(U)+2*tiny
    off=sq-p*(1-tiny)**2/budget
    require(sq<I(183)**2 and off<I(".035")**2,"geometric residual")
    upper=183*I("2e-8")+I(".035")*I(".084")
    require(upper<I(".0034"),"separation")
    print("high-frequency test at",B,"bandwidth",D)
    print("low, horizontal, side upper",*(v.show(15) for v in (low,high,side)))
    print("test norm upper",norm.show(10),"phase upper",phase.show(10))
    print("char lower",char.show(10),"damping cost upper",damp.show(10))
    print("comparison response lower",signal.show(12))
    print("residual squared upper",off.show(13),"hypothetical response upper",upper.show(10))


if __name__=="__main__":
    first()
    packet()
