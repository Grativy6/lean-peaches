"""Numerical controls independent of the outward series and contour estimates.
Run where NumPy is installed. Prints comparisons, not interval bounds.
"""
from pathlib import Path
import math
import re
import numpy as np
from numpy.polynomial.legendre import leggauss

here=Path(__file__).resolve().parent


def finite(n):
    # Integrate the exact noncentral characteristic function directly,
    # averaging over the window's Gaussian spectrum using quadrature.
    a,w=leggauss(n)
    W=w*11*np.exp(-.5*(11*a)**2)/math.sqrt(2*math.pi)
    frequencies=1.08+11*a/180
    panels=[]
    for r in np.linspace(730000,732000,9):
        t=np.arange(3,26,2)[:,None]
        d=1-2j*t*frequencies/r
        test=(np.exp(-2*t*frequencies**2/d)/d**2).real@W
        for h in np.linspace(1.099,1.100,9):
            z=h*h
            poly=np.array([0.])
            for _ in range(11):
                poly=np.polynomial.polynomial.polymul(poly,[.5*z,-z])
                poly[0]+=1
                poly/=1+.5*z
            panels.append(test[0]-z*(test[1:]@poly))
    print("finite",n,"nodes, 81 samples, exact transformed tone",
          f"{min(panels):.12f}",f"{max(panels):.12f}")
    assert min(panels)>.000891
    return np.array(panels)


def cutoffs(n):
    a,W=leggauss(n)
    def nodes(left,right):
        freq=left+(a+1)*(right-left)/2
        mu=W*(right-left)/(2*np.pi)*np.exp(-12*freq**2)
        return mu,np.exp(-4*freq**2)
    def solve(c):
        mu,u=nodes(0.,c)
        lo,hi=1.,1.5
        for _ in range(52):
            z=(lo+hi)/2
            if mu@((1-z*u)/(1+z*u)**2)>0:lo=z
            else:hi=z
        return z,2*np.sqrt(z)*(mu@(1/(1+z*u)))
    lam,gamma=solve(3.)
    base,v=nodes(0.,3.)
    def gap(z,c):
        # Avoid subtracting nearly identical whole integrals.
        m,u=nodes(c,3.)
        b,t=np.sqrt(lam),np.sqrt(z)
        inner=base@((1-b*t*v)/((1+lam*v)*(1+z*v)))
        return 2*((lam-z)/(b+t)*inner+t*(m@(1/(1+z*u))))
    print("uncut at",n,"nodes",f"{lam:.12f}",f"{gamma:.12f}")
    out=[]
    for line in (here/"premiums.dat").read_text().splitlines():
        if not line.startswith("premium"):continue
        denominator=int(line.split()[1].split("/")[1])
        left,right,L,U=map(float,re.findall(r"\d+\.\d+",line))
        delta=1/denominator
        scale=np.sqrt(1+delta)
        allowed=gamma*delta/(scale*(1+scale))
        lo,hi=.4,2.
        for _ in range(42):
            c=(lo+hi)/2
            z,_=solve(c)
            if gap(z,c)<allowed:hi=c
            else:lo=c
        price=c*np.sqrt(lam*(1+delta)/z)
        assert left<c<right and L<price<U
        print("premium 1/",denominator,"band",f"{c:.8f}",
              "feasible normalized count",f"{price:.8f}")
        out.append(c)
    return np.array(out)


if __name__=="__main__":
    assert np.max(abs(finite(96)-finite(192)))<1e-14
    # Avoid inferring precision smaller than the quadrature input errors.
    diff=np.max(abs(cutoffs(128)-cutoffs(192)))
    print("largest two-grid band difference",diff)
    assert diff<1e-10
