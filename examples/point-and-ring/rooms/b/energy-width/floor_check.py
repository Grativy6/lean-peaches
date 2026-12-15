"""Outward arithmetic for excluding 750,000 or fewer starting widths."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"energy-cost"))
import joint as j
from joint import Q,I,pi,exp,B,Z,CENTRAL,TINY

R=730000   # open lower end used for uniform estimates
U=732000
alpha=Q(".001")
beta=Q("1.04")
omega=Q("1.08")
s=180
L=2400
M=750000+12
cut=10000


def energy():
    j.TARGET=Q("23763.94")
    floor=j.acceptance()
    A=2*(j.TARGET-Q(".2947"))/pi
    b=(A/B).sqrt()
    D=2*A+800**2/(A/B)
    a,c=Q("1.099"),Q("1.1")
    assert b/c>R and b/a<U
    top=I(".044199476")
    for low,high,bound in [(Q("1.078"),a,floor),(a,c,top),(c,Q("1.149"),floor)]:
        parts=j.partition(low,high,bound)
        assert parts[0][0]==low and parts[-1][1]==high
        assert all(l[1]==r[0] for l,r in zip(parts,parts[1:]))
        worst=max((v for line in parts for v in line[2:]),key=lambda x:x.b)
        print("panel",low,high,len(parts),"pieces",worst.show(14))
        assert worst<bound
        for l,r,_,_ in parts:
            power=((l+r)/2)**2
            coefs=[power*x for x in j.power(power)]
            assert abs(coefs[0])<Q("1.3") and 1+sum(map(abs,coefs))<40
    defect=((top-floor)/a).sqrt()
    assert defect<Q(".000061")
    assert D>30000 and D<30300
    assert I(".041")**2*U/(alpha*D)<7**2
    assert (Q(".041")**2*U)/D<1
    print("scale b",b.show(4),"residual norm upper",defect.show(11))
    return defect


def tone(defect):
    def main(t):
        a=I(1)+Q(4*t,s*s)
        return exp(-2*t*omega**2/a)/a.sqrt()
    # One real-part characteristic function error, uniform in t=3,...,25.
    assert (Q(100,R))**2<Q(1,2)
    err=13*Q(100,R)**2+Q("1e-20")
    assert exp(I(-60))*4<Q("1e-20") and (2-omega)**2*s*s/2>60
    amp=main(3)-Q("1.3")*main(5)-40*main(7)-40*err
    assert amp>Q(".00087")
    norm2=pi.sqrt()*s/2*(1+exp(I(-60)))+Q("1e-20")
    assert s*s*omega**2>60 and norm2<160
    lost=defect*norm2.sqrt()
    assert lost<Q(".000772")
    assert amp-lost>Q(".00009")
    print("Gaussian main terms",*(main(t).show(10)for t in (3,5,7)))
    print("tone lower",amp.show(11),"loss upper",lost.show(11),
          "remaining lower",(amp-lost).show(11))


def contour():
    d=1-alpha-M/(beta*R)-Q(L,R)
    assert d>Q(".007")
    # Uniform bound for the shifted Gaussian transformed on the vertical
    # segment and on the two finite horizontal pieces.
    front=(2*pi).sqrt()*s*(1+Q(s*s,R)*(omega+beta+Q(cut,R)))
    power=(Q(cut,R)**2-(omega-beta)**2)*s*s/2
    center=front*exp(I(power))
    # Absolute Gaussian tails after a complex shift of at most cut/R.
    slope=Q(L,s*s)-Q(cut,R)
    t0=-Q(L*L,2*s*s)+Q(cut*L,R)
    assert t0<-55 and slope>Q(".05")
    tails=2*exp(I(-55))*((1+Q(L,R))/slope+1/(R*slope*slope))
    assert center+tails<Q("7e-8")
    # Whole-line tails beyond the central L of the test itself.
    assert Q(L*L,s*s)>170
    decay=Q(2*L,s*s)
    squared=2*exp(I(-60))**2*((1+Q(L,R))/decay+1/(R*decay**2))
    assert squared<Q("1e-19")
    sup=Q("7e-8")
    vert=7*(beta/pi).sqrt()*sup
    rays=7/(pi*I(R).sqrt())*((pi/(2*d)).sqrt()*sup+
         3*s*exp(I(-60))/d)
    assert cut*d>60 and (2*pi).sqrt()*(1+Q(L,R))<3
    total=vert+rays+Q("1e-9")
    assert total<Q("1e-6")
    print("damping",I(d).show(9),"transform upper",(center+tails).show(13))
    print("vertical",vert.show(13),"horizontal",rays.show(13),"total",total.show(13))


if __name__=="__main__":
    tone(energy())
    contour()
