"""Use the same angular objective and all-target bounds on two corpus controls.
This tests a triangle rotated as a unit, not three successive golden turns.
"""
from math import prod, isqrt
from verify_layout import (S, M, FIXED, require, up, lower_chord, upper_chord,
                           error_at)
from saddle import degrees, cosine


def golden():
    # alpha in degrees minus 120 = 420 - 180 sqrt(5).
    t = isqrt(5*S*S)
    lo = (420*S-180*(t+1))*M//(60*S)
    hi = up((420*S-180*t)*M,60*S)
    require(0 < lo < hi < M, "golden interval")
    return lo,hi


def lattice():
    # Use monotonicity to bracket gamma in (0,60) where 2 cos(gamma) = 11/7.
    lo,hi = degrees("38.21321070","38.21321071")
    require(7*cosine(2*lo)[0]>11*S and 7*cosine(2*hi)[1]<11*S, "lattice interval")
    return M-hi,M-lo  # reflection in 30 degrees leaves the old grid fixed


def control(which, angle, witness, low, high):
    nodes = [(x,x) for x in FIXED]+[(i+angle[0],i+angle[1]) for i in (0,2*M,4*M)]
    den_hi = [prod(upper_chord(a-h,b-l) for j,(l,h) in enumerate(nodes) if i!=j)
              for i,(a,b) in enumerate(nodes)]
    den_lo = [prod(lower_chord(a-h,b-l) for j,(l,h) in enumerate(nodes) if i!=j)
              for i,(a,b) in enumerate(nodes)]
    require(min(den_lo)>0, which)
    u,v = degrees(witness)
    z = [lower_chord(u+a,v+b) for a,b in nodes]
    noise, wave = error_at(z,den_hi,int.__floordiv__)
    lower = noise+5*wave
    require(low < lower, (which,lower))
    pending = [(0,M),(M,2*M)]
    top = cells = 0
    while pending:
        x,y = pending.pop()
        cells += 1
        z = [upper_chord(x+a,y+b) for a,b in nodes]
        noise,wave = error_at(z,den_lo,up)
        bound = noise+5*wave
        if bound < high:
            top = max(top,bound)
        else:
            require(y-x>1,(which,x,y))
            mid=(x+y)//2
            pending.extend([(x,mid),(mid,y)])
    print(which,"angle ticks",angle,"lower",lower,"upper",top,"cells",cells)


if __name__ == "__main__":
    print("Scale", S,"ticks per sector",M)
    control("golden",golden(),"32.301",2457564*10**10,2457565*10**10)
    control("norm 49",lattice(),"31.518",2457502*10**10,2457503*10**10)
