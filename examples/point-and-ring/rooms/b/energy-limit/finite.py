"""One-ppm controls for the descent and for the optimum in the completion."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"energy-cost"))
import joint as j
from joint import Q,I,pi,exp,ref,X,Y,Z,B,kernel,upper_pair,speed


def inside():
    # The nominal derivative is decreasing in sign test up to r=2.9.
    c=Q("2.9")
    def rates(r):
        first=second=I(0)
        for lag,a in ref.items():
            u=lag+2
            f=a*(lag/u)**2*exp(-r*r/(2*u))
            first+=f*(1-r*r/u)
            second+=f*r/u*(r*r/u-3)
        return first,second
    first,_=rates(I(c))
    last,_=rates(I(3))
    _,second=rates(I(c,3))
    err=(I(3*j.EPS)/128).sqrt()/2
    d=err*I("5.5").sqrt()
    dd=err*I("6.5").sqrt()
    assert first>d and last < -d and second < -dd
    assert speed(ref,c)>3*err and speed(ref,3)>3*err
    print("nominal derivative 2.9, 3",first.show(9),last.show(9),"error",d.show(9))
    print("nominal second derivative",second.show(9),"error",dd.show(9))


def localize():
    # Repeat only the ends of the earlier analytic exclusion at the
    # slightly larger energy 23764. The proofs use no component bound.
    j.TARGET=Q(23764)
    F=j.acceptance()
    b=((2*(j.TARGET-Q(".2947"))/pi)/B).sqrt()
    all_panels=[]
    for line in (HERE.parent/"energy-cost"/"panels.dat").read_text().splitlines():
        if line.startswith("panel "):
            l,r=map(Q,line.split()[1:3])
            all_panels.append((l,r))
    assert all(a[1]==b0[0] for a,b0 in zip(all_panels,all_panels[1:]))
    assert len(all_panels)==19
    low,high=all_panels[:3],all_panels[-2:]
    assert low[0][0]<=Q("1.078") and b/735000<low[-1][1]
    assert high[-1][1]>=Q("1.149") and b/720000>high[0][0]
    for l,r in low+high:
        a,c=upper_pair((l+r)/2)
        assert l*a+c/l<F and r*a+c/r<F
        print("excluded",l,r,"endpoint upper",max(l*a+c/l,r*a+c/r).show(13))


def witnesses():
    # The two separate competitors at any radius of the remaining annulus.
    m=I(".0408")
    assert m>I(".040799084755")
    z1=Z+Q("1e-10")
    d=Q(".999")
    press_slack=(1+j.EPS)/128-z1*z1/128-d*d*B
    remote=d*(kernel(4)*I(720000)*B*(1-Q(10,720000**2))).sqrt()
    assert press_slack>Q("1e-12") and remote>m+Q("1e-5")
    print("pressure witness",remote.show(10),"twice-pressure slack",I(press_slack).show(15))
    fee=Q(".04085")
    energy=I(".3")+pi/2*fee**2*735000/kernel(6)
    assert z1*z1*pi*j.ip(j.start(ref),j.start(ref))/2<I(".3")
    assert fee*(1-Q(6,720000**2))>Q(".04084") and energy<23700
    print("energy witness upper",energy.show(9))


if __name__=="__main__":
    inside()
    localize()
    witnesses()
