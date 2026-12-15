"""An upper example with the same true pressure and delayed turn.
All constants are rational, square roots or outward enclosures.
"""
from joint import Q,I,ref,S,pi,exp,X,Y,Z,B,UPPER,TINY,speed,gram,turn,start,ip,power,pair


R=Q("730736.731")
ALPHA=Q("741602.04975")
BETA=Q("741602.05000")
CAP=Q("0.040798975703")
FEE=Q("0.297255")

# Time-one coefficients for the center perturbation before removing its
# projection onto the turn. Only the first 32 decimal inputs are free.
LAGS="1.01 1.0124961 1.0156152 1.0195129 1.0243835 1.0304699 1.0380755 1.0475794 1.0594557 1.0742964 1.0928415 1.1160155 1.1449741 1.1811609 1.2263803 1.2828869 1.3534981 1.4417345 1.5519954 1.6897785 1.8619536 2.0771051 2.3459603 2.6819243 3.101748 3.6263635 4.2819279 5.1011271 6.1248059 7.4040043 9.0025023 11.0"
STRENGTHS="""-0.0137345455906867673 0.1615016440834646467 -0.9640839647295668558 3.9225290091961620195
-12.3099132894554678336 31.9375445984426861943 -71.6087560588104170718 143.0247388667399155598
-259.9687553817251594779 436.5320469259380402538 -684.0604496551902419011 1006.4633096336145071987
-1393.8367584171433041322 1815.2132997396468233031 -2213.4228882661066096723 2512.4206402280570879065
-2581.1641317288919396262 2424.9234650549576603769 -2025.9440022058702459391 1495.0772980394850525678
-973.7527365938289450579 563.6105148930261018568 -294.0988599690899290108 141.5244103497071540195
-65.1564683756034815283 30.9947427123693124486 -20.3214272400014852901 -9.6072996004514074367
0.4622699092756476638 -0.0410878973733999415 0.0031861511152096207 -0.0001445491926486760"""


def base():
    # Preserve the exact turn while flattening the inner peak slightly.
    a=dict(zip(map(Q,LAGS.split()),map(Q,STRENGTHS.split()),strict=True))
    assert len(a)==32 and min(a)>1 and X not in a and Y not in a
    h=Z/16-sum(turn(k)*t for k,t in a.items())
    a[Y]=h
    a[X]=-h
    assert sum(turn(k)*t for k,t in a.items())==Z/16
    residual=sum(f*g*gram(i,j) for i,f in a.items() for j,g in a.items())-Z**2/128
    m=start(a)
    cost=pi*ip(m,m)/2
    assert 0<residual<B and cost<FEE
    assert max(m)<=22 and min(m)>0 and sum(map(abs,m.values()))<10**6
    print("base cost",cost.show(12),"budget used",(I(residual)*10**14).show(8),"e-14")
    return a,residual


def check_center(row,residual):
    # Control a small L² variation via the translated heat density, even
    # where the individual signed coefficients cancel almost completely.
    d=I(residual).sqrt()
    low=Q("2.9")
    assert speed(ref,low)*Z+low*d/2<CAP
    assert speed(ref,3)*Z>3*d/2 and speed(ref,low)*Z>3*d/2
    def derivatives(r):
        der=I(0)
        curv=I(0)
        for k,a in ref.items():
            u=k+2
            f=Z*a*(k/u)**2*exp(-(r*r)/(2*u))
            der+=f*(1-r*r/u)
            curv+=f*(r/u)*(r*r/u-3)
        return der,curv
    slope,_=derivatives(I(S))
    _,curv=derivatives(I(low,3))
    bound=Q(".009")
    assert curv < -bound
    assert -Q("0.00000003")<slope<Q("0.00000003")
    err=I("0.00000003")+d*I("5.5").sqrt()/2
    peak=speed(row,S)+err**2/(2*bound)
    print("nominal second derivative",curv.show(10),"interior upper",peak.show(15))
    assert peak<CAP


def far():
    row,residual=base()
    check_center(row,residual)
    q=power(Q("1.20882"),10)
    assert sum(map(abs,q))<20
    _,a=pair(q,3,q,3,0,R,True)
    b0,b1=pair(q,4,q,4,-1,R,True)
    c,_=pair(q,3,[Q(1)],3,0,R,True)
    # Uniform margins for the eventual finite-exponential approximation.
    assert 0<ALPHA<BETA<10**6
    lo=I(B-residual)-ALPHA**2*b1/R**3-TINY
    hi=BETA**2*b0/R**3-(B-residual)-TINY
    margin=ALPHA*c/R-CAP-TINY
    energy=FEE+pi*BETA**2*a/(2*R)+TINY
    print("pressure margins times 1e16",(lo*10**16).show(8),(hi*10**16).show(8))
    print("lower speed margin",margin.show(14),"energy upper",energy.show(9))
    assert lo>0 and hi>0 and margin>0 and energy<UPPER
    # A simple near-disk alternative at the exact same two readings.
    # At time 1 add sqrt((B/2)XY)*(E_X/X-E_Y/Y) to Z*K/16.
    w=(I(B*X*Y)/2).sqrt()
    coeff=[(X,-Z/16+w/X),(Y,Z/16-w/Y)]
    total=I(0)
    for k,f in coeff:
        for h,g in coeff:
            total+=f*g*((2*k)**2*(2*h)**2/(2*k+2*h-4)**2)
    print("two-width energy",(pi*total/2).show(12))
    assert pi*total/2<I(".3")


if __name__=="__main__":
    far()
