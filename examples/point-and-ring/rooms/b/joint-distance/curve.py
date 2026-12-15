"""Enclose sample points of the limiting curve by Taylor's formula."""
from finite import I,pi,require
from math import factorial,erf,sqrt,pi as fpi


def area(a):
    q=pi*a*a/4
    # Integrate on [0,a]. Odd truncation is below the integral, even above.
    s=I(0)
    for j in range(50):
        s+=(-q)**j/((2*j+1)*factorial(j))
    low=s*a
    high=(s+q**50/(101*factorial(50)))*a
    return I.raw(low.a,high.b)


def main():
    print("ratio of factors | radius factor | count factor")
    for t in [".25",".5","1","1.5","2","2.5","3"]:
        a=I(t)
        v=area(a)
        u=1/v
        w=a/v
        formula=1/erf(sqrt(fpi)*float(t)/2)
        require(u>I(str(formula-1e-10)) and u<I(str(formula+1e-10)),"erf check")
        print(t,u.show(10),w.show(10))
    m=area(I(1))
    require(m<I(".79") and 1/m>I("1.26596926136") and 1/m<I("1.26596926138"),"balanced")
    print("two separate minima, integral",m.show(14))
    print("equal factor", (1/m).show(14))


if __name__=="__main__":
    main()
