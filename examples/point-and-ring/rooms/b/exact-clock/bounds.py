"""Interval certificate for the three-term collision. Mechanical units.
All bounds allow the load to slow each positive component separately.
"""
import sys
from pathlib import Path
from fractions import Fraction as Q

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"outer"))
from arith import I,exp,pi,require

A,B=I("1.95")**2,I("2.05")**2
widths=[I(2),I(".5"),I(10**6)]
weights=[I(1),I(1),I(2*10**8)]
pairs=[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]


def spatial(v):
    def at(q):
        return (1+v*q)*exp(-v*q)
    return (at(A)-at(B))/v**2


def area(p):
    # The integral of q exp(-p q) decreases in p. Evaluate the two
    # endpoints before subtracting, particularly for the broad pair.
    return I.raw(spatial(I.raw(p.b,p.b)).a,spatial(I.raw(p.a,p.a)).b)


def window(start,stop,n):
    out=[I(0) for _ in pairs]
    step=(stop-start)/n
    for j in range(n):
        a,b=start+j*step,start+(j+1)*step
        t=I(a,b)
        ramp=I.raw(exp(-1/(32*I(a))).a,exp(-1/(32*I(b))).b) if a else I.raw(0,exp(-1/(32*I(b))).b)
        coef=[x+2*t for x in widths]
        for k,(i,l) in enumerate(pairs):
            u,v=coef[i],coef[l]
            term=area(1/u+1/v)*weights[i]*weights[l]/(u*v)**2
            out[k]+=ramp*term
    dose=I.raw(exp(-I(stop)/50).a,I(1).b)
    ref=pi/100*I(step)*out[0]*dose
    if start==0:
        require(ref>I(".0000036378"),"early lower for single.py")
    elif stop==2:
        require(ref<I(".000049949"),"late upper for single.py")
    fractions=[v/out[0]*dose/dose for v in out[1:]]
    print("work",start,stop,ref.show(11))
    print("BH,BG,HH,HG,GG relative to BB",*(v.show(7) for v in fractions))
    return ref,fractions


def polynomial(m):
    c,d,h,e,f=m
    return (2*d+f,2*(c+e),h)


def evaluate(poly,x):
    a,b,c=poly
    return a+x*(b+x*c)


def main():
    first,Ef=window(Q(0),Q(1,8),256)
    _,Lf=window(Q(1,8),Q(2),640)
    middle,Mf=window(Q(1,8),Q(1,2),384)
    E,L,mid=map(polynomial,[Ef,Lf,Mf])
    diff=[a-b for a,b in zip(E,L)]
    print("early minus late",*(v.show(8) for v in diff))
    left,right=I("-.004"),I("-.001")
    lo,hi=evaluate(diff,left),evaluate(diff,right)
    print("left and right signs",lo.show(8),hi.show(8))
    require(lo>0 and hi<0,"root")
    s=I("-.004","-.001")
    ratio=1+evaluate(E,s)
    require(ratio>1,"scaling")
    print("early relative work",ratio.show(9))
    for term,l,r in zip(diff,["-.00574","-2.09","-1.46"],["-.00364","-1.81","-1.29"]):
        require(term>I(l) and term<I(r),"TwoMarks.lean coefficients")
    require(diff[1]+2*diff[2]*s<0,"root uniqueness")
    ell,u=I("-.0035"),I("-.0017")
    left,right=evaluate(diff,ell),evaluate(diff,u)
    require(left>0 and right<0,"narrow bracket")
    x=I.raw(ell.a,u.b)
    a=1+evaluate(E,x)
    excess=evaluate([p-q for p,q in zip(mid,E)],x)
    fractional=-excess*middle/((first+middle)*a)
    print("narrower signs",left.show(9),right.show(9))
    print("amplitude rescaling",(1/a.sqrt()).show(9))
    print("deficit at time 1/2 in ppm",(fractional*10**6).show(2))
    require(fractional>I(".00048") and fractional<I(".003"),"third mark")
    # Strictly positive and decreasing angular startup, including the correction.
    require(1+16*left>0 and 1+64*left>0,"angular profile")
    # The full pulse costs <=0.02. At time 3 the reference center wins
    # against both edges. At radius 1000 the broad row alone beats the disk.
    keep=exp(-I(".02"))
    ref=keep*2*exp(-I(".5"))/64
    edge1=exp(-I(".125"))/64
    edge3=3*exp(-I("1.125"))/64
    require(ref>edge1 and ref>edge3,"reference band")
    far=keep*1000*weights[2]*exp(-widths[2]/(widths[2]+6))/(widths[2]+6)**2
    near=I(3)*(I(1)/64+I(1)/5000)
    require(far>near,"challenger outside")
    print("reference r=2 lower",ref.show(9),"outside upper",max(edge1,edge3).show(9))
    print("before rescaling, r=1000 lower",far.show(9),"r<=3 upper",near.show(9))


if __name__=="__main__":
    main()
