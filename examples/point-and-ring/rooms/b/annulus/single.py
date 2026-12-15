"""Absolute minimum noise-radius obstruction, without assuming any
particular energy collection schedule. Reuse the five tested profiles.
"""
from pathlib import Path
import sys
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"outer"))
from arith import I,Q,K,exp,require
from upper import rows,fields,dot,unit,check_rows
from certificate import long,pi,eff

# If the radius of each of the two report intervals is at least this
# much, the observer cannot guarantee the band at any single point.
noise=I(".00486")
h=I(".00075")


def proof():
    profiles=list(map(unit,rows))
    combo=[(14*a+86*b)/100 for a,b in zip(profiles[0],profiles[1])]
    @lru_cache(maxsize=16000)
    def spatial(l,u):
        z=I.raw(l,u)
        t=exp(-2*z)
        return z*t,(1-2*z)*t

    def test(y,z):
        g,gz=spatial(z.a,z.b)
        f=y**3/256
        V=f*g
        if V<noise**2:
            return 1
        b=fields(y,z)[0]
        lower=(1-noise/I.raw(V.b,V.b).sqrt()).b
        for v in profiles:
            val=dot(v,b)
            if max(val.a,-val.b)>lower:
                return 2
        if y.b-y.a>K//16 or z.b-z.a>K//8:
            return 0
        # Use the slope throughout a box, with an exact represented center.
        mid=lambda w:I.raw((w.a+w.b)//2,(w.a+w.b)//2)
        p,q=mid(y),mid(z)
        bc=fields(p,q)[0]
        _,by,bz=fields(y,z,True)
        H=p**3/256*spatial(q.a,q.b)[0]
        best=max(profiles,key=lambda v:abs(dot(v,bc).a))
        for v in (best,combo):
            A=dot(v,bc)
            if A.b<0:
                v=[-x for x in v]
                A=-A
            F=H*(1-A)**2
            if F.a>(noise**2).b:
                continue
            B=1-dot(v,b)
            Fy=3*y*y/256*g*B**2-2*V*B*dot(v,by)
            Fz=f*gz*B**2-2*V*B*dot(v,bz)
            if F+Fy*(y-p)+Fz*(z-q)<noise**2:
                return 3
        return 0

    require(8*5*exp(-10)/256<noise**2,"external tail")
    jobs=[(I(0,2),I(0,5),0)]
    counts=[0,0,0,0]
    depth=0
    while jobs:
        y,z,i=jobs.pop()
        which=test(y,z)
        counts[which]+=1
        if which:
            depth=max(i,depth)
            continue
        require(i<60,(y.show(),z.show()))
        if 2*(y.b-y.a)>z.b-z.a:
            m=(y.a+y.b)//2
            jobs.extend([(I.raw(y.a,m),z,i+1),(I.raw(m,y.b),z,i+1)])
        else:
            m=(z.a+z.b)//2
            jobs.extend([(y,I.raw(z.a,m),i+1),(y,I.raw(m,z.b),i+1)])
    print("splits, small reference, direct, centered",counts,"depth",depth)


if __name__=="__main__":
    check_rows()
    proof()
    cost=(h/noise)**2
    cap=long()[0]*pi/32
    require(cost>cap*eff,"work versus cost")
    print("necessary spend exceeds",cost.show(12))
    print("shortfall exceeds",(cost-cap*eff).show(12))
    print("necessary conversion fraction exceeds",(cost/cap).show(10))
