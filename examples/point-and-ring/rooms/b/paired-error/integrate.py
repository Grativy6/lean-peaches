"""Direct radial integration with the independent sphere quadrature.
Does not call the analytic Gram formula or the interval routines.
"""
from math import exp,sqrt,fsum
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"charge-record"))
from direct import kernel


def calc(m):
    def row(j):
        u=j/m
        y=u*u
        a=2*y*kernel(2,4,y)
        b=3*y*kernel(2,9,y)
        ref=exp(-y/4)/16
        w=2*u
        return [w*t for t in (a*a,a*b,b*b,(a-b)**2,ref*ref,a*ref,b*ref,a/2,b/3)]
    rows=[row(j) for j in range(16*m+1)]
    data=[(v[0]+v[-1]+4*fsum(v[1::2])+2*fsum(v[2:-1:2]))/(3*m)
          for v in zip(*rows)]
    peak=exp(-.5)/32
    expected=[.168417505735,.200125900466,.28048981214,
              .04865551694,1/128,peak,3*exp(-9/8)/64,1.,1.]
    err=max(abs(i-j) for i,j in zip(data,expected))
    print("dr",1/m,"max difference on nine integrals",format(err,".4g"))
    print("Gram",*(format(y,".11f") for y in data[:3]))
    print("difference allowance",format(sqrt(.00003/128*data[3])/peak,".11f"))
    return err


if __name__=="__main__":
    coarse=calc(64)
    fine=calc(128)
    assert fine<1e-9 and coarse<1e-8
