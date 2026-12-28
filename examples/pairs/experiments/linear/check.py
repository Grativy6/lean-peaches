"""The whole rectangle of original counts that could fit each observation."""
from collections import Counter
from math import gcd
from compare import run,stream

def price(d,n):
    # Literal lower witnesses.
    h=min(n,d+1)
    return sum(d+1-2*abs(y-h//2) for y in range(h))

def fits(d,n,m,a,b):
    # Translation removes both visible counts. Each residual cell corresponds
    # to lost sales j and hidden failures k for a given blank allowance g.
    for g in range(min(n-1,d)+1):
        seen=set()
        for j in range(d-g+1):
            start=(a*j)%m
            for k in range(g+1):
                mark=(start+b*k)%m
                if mark in seen:return False
                seen.add(mark)
    return True

def test(d,n,m):
    for a in range(m):
        flags=0
        for b in range(m):
            if fits(d,n,m,a,b):flags|=1<<b
        yield d,n,m,a,flags

def build():
    for d in range(16):
        for n in range(1,18):
            yield from test(d,n,price(d,n))
    for m in (17,18):yield from test(5,4,m)

def control(rows):
    counts=Counter()
    for d,n,m,a,bits in rows:
        assert 0<=bits<1<<m
        counts[d,n,m]+=bits.bit_count()
    assert len(counts)==274
    print('PASS',sum(m*m for _,_,m in counts),'coefficient pairs on',len(counts),'indexed grids')
    print('PASS',sum(counts.values()),'working pairs across grids')
    for d in range(16):
        for n in range(1,18):
            D=d+1;h=min(n,D);t=h//2;M=price(d,n)
            flag=h%2==1 or h==D or gcd(t,D-t)==1
            assert bool(counts[d,n,M])==flag
    assert counts[4,4,12]==4 and counts[6,4,20]==8
    assert not counts[5,4,16] and not counts[5,4,17] and counts[5,4,18]
    for d,n,m in [(4,4,12),(5,4,16),(5,4,17),(5,4,18),(6,4,20)]:
        print('Allowance',d,'trials',n,'marks',m,'working pairs',counts[d,n,m])
    assert fits(5,4,18,1,5) and not fits(5,4,16,1,5)
    assert fits(4,4,12,2,3) and not fits(4,4,12,1,5)
    print('REJECT using the tall-roster slope at the clipped price. Four losses, four trials, twelve marks.')
    # The top row can participate without blanking all trials.
    assert fits(6,4,20,2,5)
    assert len({(2*0+5*y)%20 for y in (0,4)})==1
    assert (2*0+5*3)%20!=(2*0+5*4)%20
    print('PASS both extreme rows may tie. Three failures versus four remain distinct.')

spec=dict(run='Room A · #027 × #029 · One counter',date='28 Dec 2026',
 question='When can a clerk use one fixed increment for each sale and one for each failed trial without enlarging the alphabet?',
 scope='One combined allowance. At least one trial result visible. All coefficients at the minimum for d=0 to 15 and N=1 to 17. Extra prices 17 and 18 at d=5 and N=4.',
 python='Build the whole lost-sales by hidden-failures table at each blank count. Count the cells in the lower family and reject any repeated mark on a possible rectangle.',
 rust='Use the proved common-divisor test at the even clipped minimum. Otherwise compare signed differences. Compute the price directly.',
 shared='Same report promise, alphabet, coefficient order and encoding into per-sale bitsets. Both programs know the chosen grids. Only Rust uses the proposed arithmetic classification to select the working pairs.',
 finding='Four trials and four, five or six losses give 4, 0 and 8 working pairs at the optimum. With five losses the first working linear price is 18 even though the unrestricted minimum is 16.',
 breakdown='One decimal bitset for every sale increment. All bits correspond to individual trial increments, including zero.',
 limits='The universal theorem concerns working at the unrestricted optimum. The extra two marks for the four-trial example use a separate finite sweep.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,4)
