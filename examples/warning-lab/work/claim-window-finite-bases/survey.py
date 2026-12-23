"""Construct a coherent finite sample. Verify every displayed row by ordinary binomial sums."""
import json
from math import prod
from pathlib import Path
from math import factorial,comb,gcd
def S(k,n):return sum(comb(n,i) for i in range(k+1))
def poly(k,a):
    F=[1];A=[1]
    for i in range(k):
        F=[(a-i)*x+y for x,y in zip(F+[0],[0]+F)]
        A=[(i+1)*x+y for x,y in zip(A+[0],F)]
    assert A[0]==factorial(k)*S(k,a)
    return A

root=Path(__file__).resolve().parent
meters=[2,17,19,29,37,43,113]
odd=prod(meters[1:])

def horner(A,x,m):
    z=0
    for c in reversed(A):z=(x*z+c)%m
    return z

def even_row(k,b):
    # The first row column from the Lean inverse theorem, evaluated by
    # direct polynomial corrections. Check every proposed result in S itself.
    F=factorial(k)
    width=F&(-F)
    q=2**(k.bit_length()-1)
    A=[c*q**j for j,c in enumerate(poly(k,0))]
    assert all(c%width==0 for c in A)
    A=[c//width for c in A]
    slope=[i*c for i,c in enumerate(A)][1:]
    y=(F//width)<<b
    x=1
    d=1
    assert horner(A,x,2)==0
    while d<b+1:
        d=min(2*d,b+1);m=1<<d
        x=(x-(horner(A,x,m)-y)*pow(horner(slope,x,m),-1,m))%m
        assert (horner(A,x,m)-y)%m==0
    value=q*x
    assert S(k,value)%(1<<(b+1))==1<<b
    return value,q<<(b+1)

def odd_rows(k,b):
    a=2*k+1;F=factorial(k)
    u=F//(F&-F)
    first=poly(k,a)[1]
    assert gcd(first,odd)==1 and pow(2,504,odd)==1
    inv=pow(first,-1,odd)
    target=1<<b
    n=a;m=odd
    rows=[]
    for d in range(1,43):
        count=S(k,n)
        assert (target-count)%m==0
        mod=u*m
        rows.append((n%mod,mod))
        n+=F*m*((target-count)//m*inv%odd)
        m*=odd
    return rows

def construct(k):
    b=2*k+4032
    target=1<<b
    binary,L=even_row(k,b)
    previous=0;old_mod=1
    result=[]
    for d,(address,R) in enumerate(odd_rows(k,b),1):
        # n = binary + L * t, with t restricted by the odd address.
        q=((address-binary)*pow(L,-1,R))%R
        m=L*R
        n=m+binary+L*q
        assert n>previous and (n-previous)%old_mod==0 and m<=n<2*m
        previous=n;old_mod=m
        count=S(k,n)
        assert count>target and count&(count-1)
        assert count%(1<<(b+1))==target
        for p in meters:assert (count-target)%(p**d)==0
        # Store the odd multiplier only. The browser recomputes n and S.
        result.append(str(q))
    missing=target%67
    assert missing not in {S(k,r)%67 for r in range(67)}
    assert (b-2*k)%66==6 and 5544%66==0 and 5544%504==0
    print('k',k,'b',b,'42 joint rows. Outside digit',missing,'mod 67. Final row bits',n.bit_length())
    top=int(result[-1])
    assert all(top%R==int(result[i]) for i,(_,R) in enumerate(odd_rows(k,b)))
    return dict(k=k,b=b,binary=str(binary),q=str(top))

def crosschecks():
    for k,p,r,amount in [(18,19,10,10),(22,29,1,15),(22,29,4,15),
                          (22,29,6,29),(22,29,13,15),(26,37,17,37)]:
        assert [x for x in range(p) if S(k,x)%p==pow(2,r,p)]==[r]
        nxt={S(k,r+p*i)%p**3 for i in range(p)}
        assert len(nxt)==amount
        # All p^2 possible extensions of r to depth 3.
        assert nxt=={S(k,r+p*i)%p**3 for i in range(p*p)}
        assert all(v%p**2==pow(2,r,p**2) for v in nxt)
        ids=[j for j in range(p) if pow(2,r+j*p*(p-1),p**3) in nxt]
        assert len(ids)==amount
        print('Row',r,'k',k,'base',p,'stage three admitted',ids)
    assert pow(2,352,19**3) not in {S(18,n)%(19**3) for n in range(19**3)}
    assert pow(2,818,37) not in {S(22,n)%37 for n in range(37)}
    assert pow(2,1349,61) not in {S(26,n)%61 for n in range(61)}
    c=0
    for k in [2,3,14,16,18,20,22,24,26]:
        a=2*k+1;y=1<<(2*k)
        for m in [2,17,19]:
            d=1
            while m**d<=y:d+=1
            for j in [0,1,2,7]:
                power=m**(d+j)
                n=a+factorial(k)*2*y*power
                assert S(k,a)==y and S(k,n)>y and S(k,n)%(2*y)==y
                for i in range(43):
                    assert (a+i)%power==(n+i)%power and S(k,a+i)%power==S(k,n+i)%power
                    c+=1
    print('PASS',c,'shifted readings and carry controls.')

def main():
    if not __debug__:raise ValueError('Run without -O')
    rows=[construct(k) for k in range(14,27,2)]
    crosschecks()
    dest=root/'witnesses.json'
    raw=(json.dumps(rows,indent=1)+'\n').encode()
    if not dest.exists():
        with dest.open('xb') as f:f.write(raw)
    assert dest.read_bytes()==raw
    print('PASS 294 complete rows. Reproducible data',len(raw))

if __name__=='__main__':main()
