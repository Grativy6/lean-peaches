"""Rational interpolation of the two extreme replies of Gen 1 #002."""
from fractions import Fraction as F
from pathlib import Path
from math import floor,ceil
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from compare import run
# Circle anchors (2,2,1), (17/4,-1/4,1) and the extra point (4,0,1).
x=(F(2),F(17,4),F(4))
def at(z):
    return [((z-x[(i+1)%3])*(z-x[(i+2)%3]))/((y-x[(i+1)%3])*(y-x[(i+2)%3])) for i,y in enumerate(x)]
def value(samples):
    return sum(a*b for a,b in zip(at(F(3)),samples))
a=F(1,100)
lo=value((-a,a,F(-1,1000)))
hi=value((a,-a,F(1,250)))
def build():
    for p in range(1,11):
        scale=p*36000
        size=(hi-lo)*scale
        assert size.denominator==1
        for i in range(int(size)+1):
            # Interpolate along a segment of quadratics and take absolute error.
            y=lo+F(i,scale)
            assert lo<=y<=hi
            measured=y*scale
            assert measured.denominator==1
            k=abs(y)*1000*p
            near=floor(k+F(1,2))
            up=ceil(k)
            yield (p,int(lo*scale)+i,int(measured),near,up,int(abs(y)<=F(3,100)),
                   int(near<=30*p),int(near<30*p),int(up<=30*p))
def control(rows):
    assert at(F(3))==[F(5,18),F(-16,9),F(5,2)]
    assert (lo,hi)==(-F(83,3600),F(11,360))
    assert len(rows)==106160
    yes=Counter();no=Counter();safe_loss=Counter()
    for p,t,y,nearest,up,ok,naive,guard,correct in rows:
        assert t==y and correct==ok and guard<=ok<=naive
        if nearest==30*p:
            (yes if ok else no)[p]+=1
        if ok and not guard:safe_loss[p]+=1
        if y in (1080*p+9,1080*p+18):
            assert not ok
            assert naive==int(y==1080*p+9)
    assert all((yes[p],no[p],safe_loss[p])==(19,17,19)for p in range(1,11))
    print('PASS 10 grids, 19 justified and 17 excessive points per boundary cell')
    print('PASS strict rule rejects 19 valid cases per grid. Ceiling decision exact for all',len(rows),'inputs.')
    print('PASS quarter tick hidden, half tick visible. No rounding of the physical inputs.')
card=dict(run='Gen 1 · 002 · Still 30?',date='27 Dec 2026',
 question='Does a display of exactly 30 mm settle the promised three-centimetre error?',
 scope='1–10 ticks per millimetre. One sample every 1/36 tick throughout the attainable signed interval. Nearest ties round up after taking the magnitude.',
 python='Compute the Lagrange weights at the target. Interpolate between the two sharp endpoint errors with fractions. Round the exact magnitude.',
 rust='Pick a bounded extra reading and a residual circle coefficient. Evaluate the scaled quadratic at (3,1,1) using integers. Compare remainders.',
 shared='Quadratic error model, circle and extra measurement, same units, sample mesh, display convention and threshold. Shared harness and serialization.',
 finding='All 106,160 records agree. The boundary display hides 17 excessive sample values at each resolution.',
 breakdown='Strict acceptance loses 19 valid samples per grid. With outward rounding the inclusive decision is exact. Sample counts are not probabilities.',
 limits='Only these grids were enumerated. The paired proofs use the original real interval theorem for every integer precision and all feasible errors.',
 receipt='python3 -B check.py · CARD.md · inputs.json')
if __name__=='__main__':run(__file__,card,build,control,2)
