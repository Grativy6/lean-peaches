"""Recompute the named transfer with the selected old coordinates. No stored answer is consulted."""
from compare import assess,condition,point,records,solve,grade,evaluate
from clocks import *
from itertools import combinations
from functools import lru_cache
import sys,json,re
sys.path.insert(0,str(kit/'the-lost-slip'))
from lostmail import compare_report
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
    vs=[x*y for x in a for y in b]
    return min(vs),max(vs)
def slopes(f):
    # Evaluate the sufficient interval test over the entire fine square.
    ps=[((2*x-1,2*x+1),(2*y-1,2*y+1))for x,y in pairs(f)]
    def dx(a,b):return sub(b[0],a[0])
    def py(a,b):return add(dx(a,b),mul((20,20),sub(b[1],a[1])))
    def turn(a,b,c):
        return mul((20,20),sub(mul(dx(b,c),sub(b[1],a[1])),mul(dx(a,b),sub(c[1],b[1]))))
    need(all(turn(*tri)[0]>0 for tri in combinations(ps,3)),'convexity')
    for i,z in enumerate(ps):
        p,q,r,s=ps[:i]+ps[i+1:]
        g=mul(turn(p,q,r),py(q,s))
        h=mul(turn(q,r,s),py(p,q))
        def step(D):
            return sub(mul(g,mul(D(r,s),py(p,z))),mul(h,mul(D(p,r),py(s,z))))
        U=step(py)
        V=add(sub(step(dx),mul(g,turn(r,s,z))),mul(h,turn(p,r,z)))
        need(0<V[0]<=V[1]<U[0],'tilt slope')
@lru_cache(None)
def setup(a,b):
    need((a,b)in records(),'unsupported clock pair')
    f,active,_=condition(a,b)
    slopes(f)
    o=flat(readings(clocks[a],a));k=10**(b-a)
    for i in range(10):
        # Directly intersect the latest square with the older interval.
        lo=max(2*f[i]-1,k*(2*o[i]-1));hi=min(2*f[i]+1,k*(2*o[i]+1))
        need(hi-lo==2-((active>>i)&1),'width')
        need((hi if sign(i)>0 else lo)==2*f[i]+sign(i)*(1-((active>>i)&1)),'active wall')
    return f,active,o
def report(a,b,m):
    need(all(type(x)is int for x in [a,b,m]),'integer input')
    f,active,o=setup(a,b)
    need(m>=0 and m&~active==0,'only eligible wall choices may be named')
    h,d=assess(f,m)
    z=point(f,m)
    if d<0:
        fit=solve(z)
        need(grade(fit)=='E' and all(evaluate(fit,*v)==0 for v in z),'ellipse')
        for i,v in enumerate(flat(z)):
            need(abs(v-2*f[i])<=1 and (not(m>>i&1) or abs(v-2*10**(b-a)*o[i])<=10**(b-a)),'outside')
    return dict(format='wall-choices/1',before=a,after=b,schedule=clocks[a],denominator=T,
        kept=m,eligible=active,price=m.bit_count(),earlier=o,latest=f,corner=flat(z),units=2*10**b,
        tiltedLead=str(h),tiltedDelta=str(d),verdict='forced'if h<0 else'ellipse')
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    for name in ['before','after','mask']:p.add_argument(name)
    p.add_argument('--compare',type=Path)
    a=p.parse_args()
    try:
        nums=[a.before,a.after,a.mask]
        need(all(re.fullmatch('0|[1-9][0-9]{0,3}',n)for n in nums),'expected three canonical nonnegative integers')
        out=report(*map(int,nums))
        if a.compare:compare_report(a.compare,out)
    except (OSError,ValueError,RecursionError)as e:
        print(json.dumps(dict(error=str(e))));sys.exit(2)
    print(json.dumps(out,indent=2))
    sys.exit(0 if out['verdict']=='forced'else 1)
