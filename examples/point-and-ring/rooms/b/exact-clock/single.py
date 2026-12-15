"""Rigorous cumulative ratio and the time-three peak comparison for one width."""
from bounds import I,Q,exp,require,A,B


def switch(t):
    if t<=Q(1,2000):
        return I.raw(0,exp(I(-62)).b)
    return exp(-1/(I(t)*32))


def broad(t):
    # Lower bound on the free squared angular ratio versus the initial value.
    a=I("9.5")
    return (a/(a+2*t))**4*exp(4*A*t/(a*(a+2*t)))


def integral(n,start,end,weighted):
    h=(end-start)/n
    total=I(0)
    for j in range(n):
        l,r=start+h*j,start+h*(j+1)
        u=I.raw(switch(l).a,switch(r).b)
        # For the threshold width the free ratio is decreasing in t.
        total+=u*(I.raw(broad(I(r)).a,broad(I(l)).b) if weighted else 1)
    return I(h)*total


def peak_sq(z):
    return z*exp(1-z)


def main():
    # Reference bounds used here are checked against the independent
    # enclosures in bounds.py, in the same run.
    m=I(".997")/I("1.003")
    first=I(".0000036378")
    last=I(".000049949")
    ref=m*first/(first+last)
    require(first/last>I(".0728") and ref*15>1,"reference accepts")
    early=integral(512,Q(0),Q(1,8),False)
    late=integral(512,Q(1,8),Q(2),True)
    y=exp(I(".04"))*early/late
    wide=y/((1+y)*m)
    require(y<I(".070") and wide*15<1,"wide rejected")
    print("reference display fraction lower",ref.show(8))
    print("wide true increment ratio upper enclosure",y.show(9))
    print("wide display fraction upper enclosure",wide.show(8))
    # The squared free speed relative to the peak is z exp(1-z),
    # z=2r²/(a+6). The inner edge is worst at a=0.
    one=peak_sq(I(1)/3).sqrt()
    three=peak_sq(I(9)/4).sqrt()
    final=peak_sq(I(36)/31).sqrt()
    require(one<I(".81") and three<I(".81") and exp(-I(".02"))>I(".98"),
            "a <= 2")
    require(B-A<I(".400001") and Q(41,20)**2-Q(39,20)**2==Q(2,5),"annulus")
    keep=1-I(".02")*I(".4")/(2*I(".75"))
    require(final<I(".9942") and keep>I(".9946"),"2 <= a <= 9.5")
    print("edge ratios",one.show(8),three.show(8),final.show(8))
    print("remaining peak fraction lower for a>=2",keep.show(9))


if __name__=="__main__":
    main()
