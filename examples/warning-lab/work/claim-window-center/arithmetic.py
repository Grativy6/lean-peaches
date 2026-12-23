"""Arithmetic controls for the uniform gap. No external packages."""
from math import comb
def check(ok,name):
    if not ok:raise ValueError(name)
def v(x):return (x&-x).bit_length()-1

def verify():
    powers=0;tested=0
    row=[1]
    for n in range(1,1540):
        row=[s+t for s,t in zip([0]+row,row+[0])]
        running=1
        for k in range(1,min(512,n-1)+1):
            running+=row[k]
            if n<=3*(k+1):
                check((running.bit_count()==1)==(n==2*k+1),(n,k))
                powers+=int(running.bit_count()==1)
                tested+=1
    print("PASS",tested,"non-saturated cases through 512 allowances,",powers,"first hits")
    B=[1]
    for d in range(1,301):
        B.append(B[d//2]*comb(d,d//2))
        check((d+1)*B[d]<=4**d,(d,"common bound"))
        check(all(B[d]%comb(d,i)==0 for i in range(d+1)),(d,"common divisor"))
    ntests=0
    for a in range(2,181):
        for d in range(a+1):
            n=2*a+d
            t=d//2
            C=comb(n,a)
            L=comb(a+t,t)*B[t]
            center=2**n-2*sum(comb(n,j)for j in range(a))
            T,r=divmod(L*center,C)
            check(not r and T>0 and T<=2**(d+1)*comb(a+d,t),(a,d,'middle'))
            check(2**v(C)<=n and 2**v(center)<=n*T,(a,d,'valuation'))
            check(27**a*comb(2*a,t)**2<=256**a,(a,t,'tilt'))
            ntests+=1
    print("PASS all 301 row multipliers and",ntests,"central block comparisons")
    for a in range(109,2049):
        check(81*a*a*1024**a<27**a*comb(3*a,a)**2,(a,'ratio'))
    check(sum(comb(7,i)for i in range(2))==8,'boundary at 7')
    print("PASS reference inequality from 109 through 2048, sharp boundary at 7")

if __name__=='__main__':verify()
