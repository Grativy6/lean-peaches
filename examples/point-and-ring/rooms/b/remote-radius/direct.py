"""Independent numerical test in the angle between the two starting vectors.
No moment or interval arithmetic from bounds.py is used here. The very
distant angular integral is truncated at a rescaled variable of 30.
"""
from math import exp,pi,sqrt,sin,e,fsum


def scalar(r):
    return r/2*exp(.5-r*r/8)


def product(r,s,n=128):
    if abs(r-s)>100:  # underflows in the example
        return 0.
    top=min(pi,30/sqrt(r*s))
    step=top/(2*n)
    def term(j):
        theta=j*step
        v=r*s*sin(theta/2)**2
        return sin(theta)**2*exp(-((r-s)**2+4*v)/8)*(4+(r+s)**2/4-v)
    area=step/3*(term(2*n)+fsum((4 if j%2 else 2)*term(j) for j in range(1,2*n)))
    return e*r*s/(4*pi)*area


def maximum(f,l,r):
    for _ in range(48):
        a=(2*l+r)/3
        b=(l+2*r)/3
        if f(a)<f(b):
            l=a
        else:
            r=b
    x=(l+r)/2
    return x,f(x)


def main(n):
    R=15367.4666
    K=lambda a,b:product(a,b,n)
    rr=K(R,R)
    norm=rr+K(2,2)-2*K(2,R)-(1-scalar(R))**2
    beta=(1+4e-9)/norm
    def v(s):
        return scalar(s)*(1+beta*(1-scalar(R)))+beta*(K(s,R)-K(s,2))
    inner=maximum(v,1,3)
    outer=maximum(v,R-.01,R+.01)
    print(f"panels {2*n}, diagonal {rr:.10f}, beta {beta:.15f}")
    print(f"peak samples near {inner[0]:.8f} and {outer[0]:.8f}")
    print("scaled v(R) minus inner and upper edge",format(v(R)-inner[1],".6g"),
          format(v(R)-v(15367.467),".6g"))
    assert abs(rr-33330.1156318744)<1e-8
    assert 1.9999<inner[0]<1.99995 and 15367.466<outer[0]<15367.467
    assert v(R)>max(v(15367.467),inner[1])+5e-10


if __name__=="__main__":
    main(128)
    main(256)
