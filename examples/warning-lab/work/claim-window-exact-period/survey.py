"""Cross-check the period and the GCD formula using only integer arithmetic."""
from math import comb,gcd,lcm,prod

def S(n,k):
    return sum(comb(n,i) for i in range(k+1))

def powers(m,k):
    t=[]
    for p in range(2,m+1):
        if m%p:continue
        z=1
        while z*p<=k:z*=p
        t.append(z)
        while m%p==0:m//=p
        if m==1:break
    return t

def period(m,k):
    return m*prod(powers(m,k)) if k else 1

def main():
    if not __debug__:raise ValueError('Run with assertions enabled')
    checks=0
    for k in range(1,27):
        L=lcm(*range(1,k+1))
        assert [S(i,k)%2 for i in range(1,k+2)]==[0]*k+[1]
        for D in range(1,257):
            target=D//gcd(D,L)
            assert target==gcd(*(comb(D,i) for i in range(1,k+1)))
            for n in (0,1,k+1,42,137):
                assert gcd(*(S(n+D+i,k)-S(n+i,k) for i in range(k)))==target
            for m in range(1,73):
                assert (D%period(m,k)==0)==(target%m==0)
                checks+=1
    assert period(42,17)==42336
    assert lcm(*range(1,18))*42==514594080
    print('PASS',checks,'modulus/allowance/shift triples, five full blocks per allowance and shift.')
    print('PASS binary sharpness for all 26 allowances, exact 42 and 17 example.')
if __name__=='__main__':main()
