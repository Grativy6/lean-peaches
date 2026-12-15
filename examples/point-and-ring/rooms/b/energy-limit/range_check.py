"""Scale-invariant controls through one ppm in each of the two errors.
Only outward-rounded comparisons at fixed rational inputs are used here."""
from finite import Q,I,pi,exp,ref,X,Y,Z,B,kernel,speed,j

SAFE=Q("23763.6")
OPEN=Q("23764.2")
SMALL=720000
LARGE=737000


def locate():
    m=j.reference()
    peak=Z*m-(I(j.CENTRAL)*B).sqrt()
    # Outer radius is R=r/t. These two bounds use 0<t<=1.
    lo=(I(B)*kernel(4)*(700000+10/Q(60000))).sqrt()+j.TINY
    hi=(2*OPEN/pi*kernel(6)/745000).sqrt()
    assert lo<peak and hi<peak
    print("coarse interval",lo.show(10),peak.show(10),hi.show(10))
    for cost in (SAFE,OPEN):
        A=2*cost/pi
        b=(A/B).sqrt()
        level=b*(Z*m-j.TINY)**2/(2*A)-(j.CENTRAL+j.TINY)/b
        assert b/745000>Q("1.078") and b/700000<Q("1.149")
        print("scaled cost",cost,"endpoint limit",level.show(14))
        if cost==SAFE:
            cap=I(".04419950")
            regions=[(Q("1.078"),Q("1.149"))]
        else:
            left,right=Q("1.09025"),Q("1.1157")
            assert b/LARGE<left and b/SMALL>right
            cap=I(".04419890")
            regions=[(Q("1.078"),left),(right,Q("1.149"))]
        assert cap<level
        for start,stop in regions:
            panels=j.partition(start,stop,cap)
            assert panels[0][0]==start and panels[-1][1]==stop
            assert all(p[1]==q[0] for p,q in zip(panels,panels[1:]))
            for l,r,x,y in panels:
                assert max(x,y)<cap
                print("panel",l,r,"upper",max(x,y).show(13))


def upper():
    R=Q(730739)
    a0,a1=Q("741606.7"),Q("741606.8")
    poly=j.power(Q("1.20882"))
    assert sum(map(abs,poly))<20
    # Uniform over the actual radii >=R, using scaled radius R.
    _,a=j.pair(poly,3,poly,3,0,R)
    b0,b1=j.pair(poly,4,poly,4,-1,R)
    c,_=j.pair(poly,3,[Q(1)],3,0,R)
    eps1=B-a0**2*b1/R**3-j.TINY
    eps2=a1**2*b0/R**3-B-j.TINY
    toll=I(".298")+pi/2*a1**2*a/R+j.TINY
    gain=a0*c/R-I(".040799085")-j.TINY
    assert eps1>0 and eps2>0 and toll<OPEN and gain>0
    print("pressure/scale margins times 1e15",(eps1*10**15).show(6),(eps2*10**15).show(6))
    print("witness upper",toll.show(10),"speed gain",gain.show(12))


def separate():
    # One comparison meets the energy test, the other meets the pressure
    # test. Both can be chosen with exact turn and a strict speed gap.
    assert 2*pi*j.ip(j.start(ref),j.start(ref))/4<I(".298")
    v=Q(".04082")
    energy=I(".298")+pi/2*v*v*LARGE/kernel(6)+j.TINY
    assert energy<I(23700)
    assert v*(1-Q(6,SMALL**2))>Q(".04081")
    peak=(kernel(4)*I(SMALL)*B*(1-Q(10,SMALL**2))).sqrt()*Q(".999")
    assert peak>Q(".0409")
    print("separate margins, scaled initial energy below",energy.show(9),
          "pressure-feasible peak above",peak.show(10))
    # A Gaussian tail at radii >=700000/t absorbs inverse powers of t.
    assert 700000**2/120>1000
    assert exp(I(-60))<Q("1e-24") and Q("1e-24")**4*10**50<j.TINY


if __name__=="__main__":
    locate()
    upper()
    separate()
