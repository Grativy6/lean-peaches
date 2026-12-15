"""Independent exact cross-energy computations for the two-clock client.

All widths, strengths and times are rational. Energy and pairings below
are divided by pi. No symbolic or numerical package is required.
"""
from fractions import Fraction as Q


def require(truth,label):
    if not truth:
        raise ArithmeticError(label)


def dot(s,f,g):
    return sum(Q(C)*D/(2*(a+b+4*s)**2) for C,a in f for D,b in g)


def spin(c,f):
    return sum(Q(C)/(a+2*c)**2 for C,a in f)


def negate(f):
    return [(-C,a) for C,a in f]


ref=[(1,2)]


def trials():
    count=0
    for s in map(Q,[0,1,3,5]):
        matched=1+2*s
        for c in map(Q,[0,1,Q(5,2),Q(23,8),3,Q(7,2),7,11,15]):
            h=[((1+2*c)**2,1), (-(2+2*c)**2,2)]
            require(spin(c,h)==0,"axis zero")
            overlap=dot(s,ref,h)
            require(2*overlap==spin(matched,h),"cross match")
            require((overlap==0)==(c==matched),"only one zero")
            require(dot(s,h,h)>0,"energy positive")
            z=-2*overlap/dot(s,h,h)
            other=ref+[(z*C,a) for C,a in h]
            require(dot(s,ref,ref)==dot(s,other,other),"same energy")
            require(spin(c,ref)==spin(c,other),"same spin")
            require((z==0)==(c==matched),"unchanged only when matched")
            count+=1
    print(count,"one-pair tests of the two-width obstruction")
    count=0
    for s in map(Q,[0,1,3,5]):
        for delay in [Q(-1,2),Q(-1,1000),Q(0),Q(1,1000),Q(1,2)]:
            c=1+2*s+delay
            u,v=2+2*s,2*(c-s)
            k=8*v*v/(u+v)**2
            H=[(k,2*c-4*s),(-1,2)]
            require(spin(c,H)==spin(c,ref),"mirror spin")
            require(dot(s,H,H)==dot(s,ref,ref),"mirror energy")
            x=(1+2*s-c)/(1+c)
            gap=H+negate(ref)
            ratio=dot(s,gap,gap)/dot(s,ref,ref)
            require(ratio==4*x*x*(2-x*x),"attainment")
            G=[(Q(-3,5),Q(7,3)),(Q(1,11),Q(1,5)),(2,3)]
            a=G+negate(ref)
            b=G+negate(H)
            require(dot(s,a,a)+dot(s,b,b)==2*(dot(s,G,G)+dot(s,ref,ref))-k*spin(c,G),
                    "distance sum")
            if s==1:print("s=1, delay",delay,"sharp relative discrepancy energy",ratio)
            count+=1
    print(count,"exact checks of the sharp discrepancy and its attaining flow")
    for x in (Q(3,4),Q(5,4)):
        f=[(x*x,4*x*x-2)]
        require(dot(1,f,f)==Q(1,128),"shared bill")
        require(spin(Q(23,8),f)==Q(1,64),"early stamped sample")
        print("early stamp at 23/8",f,"peak q",2*(1+x*x))


if __name__=="__main__":
    trials()
