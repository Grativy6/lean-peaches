"""An explicit three-width inside family passing through the quoted energies.
The exact equalities follow from projection, as explained in level.md.
"""
from joint import Q,I,pi,B,X,Y,Z,turn,gram

A=Q("0.000000001")
U=1+A/2
C=2*A/(A+2)**2


def family(t):
    # P_a has width A and strength 2A. At time one it is C E_U.
    # Subtract its signed turn times K before rescaling the residual.
    d=(I(B*X*Y)/2).sqrt()
    w=t*C
    v={X:d/X+w*turn(U), Y:-d/Y-w*turn(U), U:w}
    n=sum(a*b*gram(u,j) for u,a in v.items() for j,b in v.items())
    assert n>0
    k=(B/n).sqrt()
    profile={X:-Z/16+k*v[X],Y:Z/16+k*v[Y],U:k*v[U]}
    raw={2*u-2:4*u*u*a for u,a in profile.items()}
    E=pi/2*sum(a*b/(u+j)**2 for u,a in raw.items() for j,b in raw.items())
    return E


if __name__=="__main__":
    print("starting width",A)
    assert C*I(124)*I(U).sqrt()<I(B).sqrt()
    for t in [0,122,124]:
        print("t",t,"energy",family(t).show(11))
    assert family(0)<I(".3") and family(122)<23760 and family(124)>23764
    lo,hi=Q(122),Q(124)
    for _ in range(29):
        m=(lo+hi)/2
        if family(m)>Q("23763.94"): hi=m
        elif family(m)<Q("23763.94"): lo=m
        else: raise AssertionError(m)
    print("t bracket for energy 23763.94",I(lo,hi).show(10))
