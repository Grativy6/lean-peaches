"""Independent integer and rational controls for the impact. Standard Python only."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt


def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def sub(x, y):
    return tuple(a-b for a,b in zip(x,y,strict=True))


def scale(k, x):
    return tuple(k*a for a in x)


def sq(x):
    return dot(x,x)


def cross(x,y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))


# The room supplies initial centers, incoming velocity, and radii, all in SI.
U = (F(9,2),0,0)
start = (F(-13,4),-1,F(-1,2))
diameter = 2*F(3,4)


def contact():
    a,b,c = sq(U), 2*dot(start,U), sq(start)-diameter**2
    delta = b*b-4*a*c
    root = F(isqrt(delta.numerator),isqrt(delta.denominator))
    assert root**2 == delta
    time = (-b-root)/(2*a)
    p = sub(start,scale(-time,U))
    assert time == F(1,2) and sq(p)==diameter**2
    n = scale(-1/diameter,p)
    assert dot(U,n)>0 and sq(n)==1
    return n


def all_three(a,b,n):
    return (a == sub(U,b) and sq(a)+sq(b)==sq(U)
            and dot(sub(b,a),n)==dot(U,n))


def test():
    n=contact()
    hit=scale(dot(U,n),n)
    assert hit==(2,2,1)
    center=(F(13,4),1,F(1,2))
    passed=0
    on_quarters=[]
    for i,j,k in product(range(-18,19), repeat=3):
        # Independent integer equations. Blue's components are i/4, j/4, k/4.
        energy=(18-i)**2+j*j+k*k+i*i+j*j+k*k==18**2
        rebound=2*(2*i-18)+4*j+2*k==36
        circle=(i-13)**2+(j-4)**2+(k-2)**2==45 and 2*(i-13)+2*(j-4)+(k-2)==0
        assert (energy and rebound)==circle
        if circle:
            b=(F(i,4),F(j,4),F(k,4))
            assert all_three(sub(U,b),b,n)
            on_quarters.append(b)
    print(37**3,"quarter-grid candidates,",len(on_quarters),"pass all three checks.")
    assert [b for b in on_quarters if b[2]==1] == [hit,(F(17,4),-F(1,4),1)]
    assert [b for b in on_quarters if not any(cross(b,n))]==[hit]
    assert (F(13,4),F(7,4),-1) in on_quarters and U in on_quarters
    assert sub(U,center)==scale(-1,sub(hit,center))
    # Generate rational points independently using the diameter and a cross product.
    axis=sub(hit,center)
    side=cross(n,axis)
    assert sq(axis)==sq(side)==F(45,16) and dot(axis,side)==0
    samples={(F(-1),F(0))}
    for p in range(-28,29):
        for q in range(1,29):
            if gcd(p,q)==1:
                samples.add((F(q*q-p*p,q*q+p*p),F(2*p*q,q*q+p*p)))
    for s,t in samples:
        b=tuple(c+s*d+t*e for c,d,e in zip(center,axis,side,strict=True))
        assert all_three(sub(U,b),b,n)
        assert (not any(cross(b,n))) == (b==hit)
        assert sq(b)==9+sq(sub(b,hit))
        assert (b[2]==1 and b[1]>0)==(b==hit)
        passed+=1
    print(passed,"rational points passed. Exactly one sampled kick was normal.")
    print("Correct, swapped, wrong-way and equal-depth controls all matched.")
    assert not all_three(U,(0,0,0),n)
    print("Skipping the impulse preserves energy and momentum but fails separation.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    test()
