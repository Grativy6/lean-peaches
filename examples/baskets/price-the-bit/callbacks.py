"""Price unique reports, once each. Pilot only, no arrival distribution."""
from math import isqrt
from check import oracle
from verify import require

def generators(n):
    c,d=6,8
    while 2*c*c<=n:
        require(2*c*c==d*(d+1),'equation')
        u,v=3*c-2*d-1,3*d-4*c+1
        require(0<u<c and 0<v<d and 2*u*u==v*(v+1),'descent')
        require((c,d)==(3*u+2*v+1,4*u+3*v+1),'inverse')
        yield c,d
        c,d=3*c+2*d+1,4*c+3*d+1

def prices(n):
    s=sum(n//(c*c) for c in range(2,isqrt(n)+1))
    t=sum(n//(d*(d+1)) for d in range(1,isqrt(n)+1))
    small=[(c,(isqrt(8*c*c+1)-1)//2) for c in range(2,isqrt(n//2)+1)
           if isqrt(8*c*c+1)**2==8*c*c+1]
    require(small==list(generators(n)),'missing overlap')
    a=sum(n//(2*c*c) for c,d in small)
    return s,t,a,s+t-a

if __name__=='__main__':
    running=[0,0,0,0]
    for n in range(513):
        for j in range(n):
            tag,g,c,d,x,y=oracle(n,j).split()
            flags=(x!='0',y!='0',tag=='ask',tag!='none')
            for i,f in enumerate(flags):running[i]+=f
        require(tuple(running)==prices(n),('wrong census',n,running,prices(n)))
    print('PASS cumulative menus at each cap from 0 through 512')
    print('H cap | square | triangle | both | distinct | both/distinct')
    for n in [71,72,512,2450,83232,10**6,10**9,10**12]:
        s,t,a,k=prices(n)
        print(n,s,t,a,k,f'{100*a/k:.6f}%',sep=' | ')
    bound=2**64-1
    print('At the 64-bit limit, recurrence prediction for both only',
          sum(bound//(2*c*c) for c,d in generators(bound)))
