"""Verify the two proposed measurements over every possible peak radius."""
from arith import I,Q,P,exp,require,qcharge,factorial


def cover(test,a,b):
    """Accepted leaves form an exhaustive dyadic subdivision."""
    count=maxlevel=0
    work=[(Q(a),Q(b),0)]
    while work:
        a,b,h=work.pop()
        if test(I(a,b)):
            count+=1
            maxlevel=max(maxlevel,h)
        else:
            require(h<55,(test.__name__,str(a),str(b)))
            mid=(a+b)/2
            work.extend([(a,mid,h+1),(mid,b,h+1)])
    return count,maxlevel


def prove(radius,plain):
    # time=7/4, previous energy at 1, target time=3, harvester radius 2
    c=I(7)/4
    r=I(radius)
    d=2*(c-1)
    p=(4-d)/(4+d)
    k=8*r*r/(4+d)**2
    z=r*r/(2*d)
    N=P(z*z)*exp(-2*p*z)/(1-p*p)**2
    u=r*exp(-r*r/(4+d))/(4+d)**2
    J=qcharge(2/(1+c))
    print("radius",radius,"J",J.show(12),"v0",u.show(12),"N",N.show(11))
    if plain:
        j=I(1)/32
        require(J>j,"credit")
        err=I("0.00075")/j.sqrt()
        threshold=I("0.0289")
        require(u-err>threshold,"reference report")
        read=(threshold-err)/(u*I("1.01").sqrt())
        require(read>I(".74"),"read")
        gamma=I(".47")
    else:
        err=I("0.0009341")/J.sqrt()
        read=1-2*err/u
        gamma=I(".53348")
    require(read>0 and N-read**2<gamma,"support")
    print("  point error",err.show(),"normalized lower",read.show(),"squared allowance",gamma.show(5))

    def gradient(w):
        v=P(w*w)
        S=(1-4*w+8*w*w)*v-8*w**3*P(w*w,1)
        C=exp(-p*w)*((1-2*(1+p)*w)*P(k*w)+2*k*w*P(k*w,1))
        return C*C>gamma*S

    def profile(w):
        return w.sqrt()*exp(-(1+p)*w)*P(k*w)

    def A(b,w):
        return (b*w).sqrt()*exp(-b-w)*P(b*w)

    def compare(r0,sig):
        b=I(r0)**2/8
        cb,ab=profile(b),A(b,b)

        def val(w):
            C=cb-sig*profile(w)
            S=ab+A(w,w)-2*sig*A(b,w)
            return C,S

        def test(w):
            C,S=val(w)
            if C.a<=0:
                return False
            if C*C>gamma*S:
                return True
            # Centered first-order enclosure to avoid cancellation near a tie.
            mid=I.raw((w.a+w.b)//2,(w.a+w.b)//2)
            u,v=val(mid)
            B=1/(2*w)
            Cp=-sig*w.sqrt()*exp(-(1+p)*w)*((B-1-p)*P(k*w)+k*P(k*w,1))
            Sp=exp(-2*w)*((1-2*w)*P(w*w)+2*w*w*P(w*w,1))
            Sp-=2*sig*(b*w).sqrt()*exp(-b-w)*((B-1)*P(b*w)+b*P(b*w,1))
            return u*u-gamma*v+(w-mid)*(2*C*Cp-gamma*Sp)>0
        return test

    a=Q(9,8)
    b=Q(81,50)
    h=Q(25,8)
    for tag,f,lo,hi in [
        ("inner derivative",gradient,0,Q(1,8)),
        ("outer derivative",gradient,a,b),
        ("positive near",compare("2.625",1),b,h),
        ("positive far",compare(2,1),h,16),
        ("reverse",compare("1.6046",-1),b,16)]:
        n,j=cover(f,lo,hi)
        print(" ",tag,"leaves",n,"depth",j)

    # w>=16. Poisson atom bound for the squared norm.
    require(exp(-16)*16**16/factorial(16)<I(".1"),"tail norm")
    require(k<1 and p>I(".45"),"profile tail")
    Ctail=4*exp(-I("1.45")*16+8)
    cross=I(8).sqrt()*exp(-(4-I(".5").sqrt())**2)
    C=profile(I(".5"))-Ctail
    S=A(I(".5"),I(".5"))+I(".1")+2*cross
    require(C>0 and C*C>gamma*S,"infinite tail")
    print("  tail C^2 / S lower bound", (C*C/S).show())


if __name__=="__main__":
    prove("1.75",True)
    prove("1.9291",False)
