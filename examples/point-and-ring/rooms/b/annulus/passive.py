"""Enclosures for a passive shell load and the short-time limiting work.
The source is supported on 1.95 < r < 2.05. The analytic estimates that
connect the heat response to these numbers are given in attainable.md.
"""
from certificate import a,b,Q,I,pi,exp,eff,weighted,require


def base(t,q):
    return exp(-q/(2*(1+t)))/(1+t)**2


def charge(n):
    # Comparison of the radial four-dimensional heat response with
    # ordinary one-dimensional heat after multiplication by r^(3/2).
    R=I(41)/39
    C=(1+R*R.sqrt())/(20*(2*pi).sqrt())
    loss=pi*C*Q(9,20)
    minimum=I(".087")
    require(base(Q(0),b)>minimum and base(Q(1),b)>minimum,"endpoints")
    require(loss<I(".059"),"heat response")
    require(minimum-loss>I(".028"),"positive on source")
    # The full-strength plateau in squared radius.
    A,B=a+Q(1,1000),b-Q(1,1000)
    mass=(B**2-A**2)/2
    mean=(B**3-A**3)/(3*mass)
    T=Q(99,100)
    delta=Q(1,10000)
    total=I(0)
    for j in range(n):
        u,v=T*j/n,T*(j+1)/n
        left,right=base(u,mean),base(v,mean)
        # min of the two point intervals encloses the minimum by unimodality.
        low=I.raw(min(left.a,right.a),min(left.b,right.b))
        w=2*(I(v+delta).sqrt()-I(u+delta).sqrt())
        require(low>loss and w>0,"positive contribution")
        total+=w*(low-loss)
    work=pi/32*Q(9,10)*mass*total
    return C,loss,work


def check():
    print("q support",a,b)
    for n in (16,64):
        C,loss,mechanical=charge(n)
        print("panels",n,"C",C.show(12),"depletion bound",loss.show(12))
        print("mechanical at least",mechanical.show(12),"stored at least",(mechanical*eff).show(12))
    require(mechanical>I(".0178") and mechanical*eff>I(".016"),"passive schedule")
    # Short pulse: dose .99 over .02 with the same spatial plateau.
    initial=pi/32*weighted([0,1],Q(1),a+Q(1,1000),b-Q(1,1000))
    bound=initial*Q(9999,10000)/I("1.02")**4
    print("time .02 guaranteed gross",bound.show(12),"and stored",(bound*eff).show(12))
    require(bound*eff>I(".00238"),"short pulse")


if __name__=="__main__":
    check()
