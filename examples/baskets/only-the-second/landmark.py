"""Smallest paired desk example, and what happens if one fact is withheld."""
from check import catalog,observed
from verify import require
from math import isqrt

def test():
    seen=[{}, {}, {}]
    first=[None,None,None]
    counts=0
    through49=0
    for t in catalog(51):
        counts+=1
        if sum(t)<51:through49+=1
        m,(_,b)=observed(t)
        h,j=sorted(set(b+(0,)),reverse=True)[:2]
        code=(sum(t),len(b),h,j,b.count(h))
        for i,tag in enumerate([(h,j),(sum(t),h,j),code]):
            prior=seen[i].setdefault(tag,(m,t,b.count(j)))
            if prior[0]!=m:
                if i==2:require((prior[2]==b.count(h)) != (b.count(j)==b.count(h)),'unexpected bit')
                if first[i] is None:first[i]=(tag,prior,(m,t,b.count(j)))
    require(first[2] and first[2][0][0]==51,'expected the tight same-metadata pair at 51')
    print('PASS complete offices through 49 drawers',through49,'through 51',counts)
    for label,p in zip(['heights only','same drawers','same drawers, slips and copies of highest'],first):
        print(label,p)
    # Generate square and triangular coincidences. This does not establish completeness.
    c,d=1,1
    for _ in range(7):
        c,d=3*c+2*d+1,4*c+3*d+1
        require(c*c==d*(d+1)//2,'ratio')
        b=2*c+2-d
        require(2<=b<2*d and 4*c+4==2*d+2*b,'filler')
        # Smaller family uses three odd blocks on both sides and scale 8 vs 4.
        q=2*c-d
        require(2<=q<2*d and 4*c==2*d+2*q,'small filler')
        print('ratio',c*c,'square root',c,'triangle index',d,'equal metadata at drawers',8*c+3)
    require([d for d in range(2,9) if isqrt(d*(d+1)//2)**2==d*(d+1)//2]==[8],'small indices')

if __name__=='__main__':test()
