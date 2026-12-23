"""Independent integer checks of the counting experiment, spectra and displayed histories."""
from eliminate import M, P, Q, val, root
from math import comb, isqrt
from collections import Counter
from pathlib import Path
import json
if not __debug__:raise ValueError('Run without -O')
def coeff(P):
    B=[sum(comb(i,j)*p*(-3)**(i-j)*38**j for i,p in enumerate(P) if i>=j) for j in range(17)]
    B[0]-=32*M
    B[1]-=4*361
    B[2]-=13*361
    assert all(v%6859==0 for v in B)
    return [v//6859 for v in B]

Tape=coeff(P)
def F(z,m):
 u=0;r=0
 for x in reversed(Tape):
    u=(u*z+r)%m
    r=(r*z+x)%m
 return ((4+13*z)*z+19*r)%m,(4+26*z+19*u)%m


def count(n):
    return sum(comb(n,i) for i in range(17))

def values(f,n,m):
    y=0
    for i in reversed(f):y=(y*n+i)%m
    return y

def initials(limit):
    actual=Path(root/'Bend19.lean').read_text().split('def tape : Tape :=')[1].splitlines()[1]
    assert Tape==json.loads(actual)
    # Find the unique stationary point anew at each level by evaluating all extensions.
    # The target reading here comes from ordinary binomial coefficients.
    q=1;u=r=0
    starts=[]
    for d in range(1,limit+1):
        s=q*19
        r,=[r+i*q for i in range(19) if F(r+i*q,s)[1]==0]
        n=5+19*r
        target=count(n)%(361*s)
        assert M*target%(361*s)==(32*M+361*F(r,s)[0])%(361*s)
        u,=[u+i*q for i in range(19) if pow(2,5+342*(u+i*q),361*s)==target]
        starts.append(u//q)
        q=s
    assert int((root/'Bench19.lean').read_text().split('def proposal : ℕ :=')[1].splitlines()[0])==u
    print('Recreated',limit,'exceptional digits. Witness',u)
    return starts

bright={i*i%19 for i in range(1,19)}
def by_digits(ds,b):
    if b%18==17:return 1
    if b%18!=5:return 0
    if b%342!=5:return 2
    j=b//342
    for i,d in enumerate(ds):
        v=(j-d)%19
        if v:return 0 if i%2==0 and 2*v%19 in bright else i+3
        j//=19
    return None

def by_signal(b,limit):
    if b%18==17:return 1
    if b%18!=5:return 0
    q=19**limit
    v=values(Q,M*pow(2,b,q),q)
    if not v:return None
    k=0
    while v%19==0:k+=1;v//=19
    return 0 if k%2==0 and v%19 in bright else k+1

def motion(ds):
    actual=5;w=342
    for i,d in enumerate(ds):
        ch=[actual+j*w for j in range(19)]
        tails=[by_digits(ds[:i+1],a) for a in ch]
        assert tails==[by_signal(a,i+3) for a in ch]
        assert tails[d] is None and tails.count(None)==1
        assert tails.count(0)==(0 if i%2 else 9)
        assert tails.count(i+3)==(18 if i%2 else 9)
        actual=ch[d];w*=19
    print('PASS 798 child statuses including 42 carried positions.')

def check_windows(ds):
    assert {i for i in range(1,20) if pow(2,i,19)==1}=={18}
    for d in range(1,5):
        width=19**d
        period=18*19**(d-1)
        # Build all outputs in ordinary Pascal rows, then compare with the independent digit rule.
        row=[1]*17
        ways=Counter()
        for n in range(width):
            ways[row[-1]]+=1
            for i in range(16,0,-1):row[i]=(row[i]+row[i-1])%width
        if d>=3:assert ways[pow(2,1031,width)]==38
        hits=0;v=1
        for b in range(period):
            stop=by_digits(ds,b)
            assert stop is not None
            assert bool(ways[v])==(not stop or d<stop),(b,d)
            v=v*2%width
            hits+=int(bool(stop and stop<=d))
        assert v==1 and hits==79*period//720
        print('Depth',d,'row endings',width,'exponents',period,'failures',hits)
    last=500000
    cost=[]
    for b in range(last):
        h=by_digits(ds,b)
        assert h==by_signal(b,44) and h is not None
        cost.append(int(bool(h)))
    prefix=[0]
    for t in cost:prefix.append(prefix[-1]+t)
    for size in [18,342,6498,123462]:
        distribution=Counter(prefix[i+size]-prefix[i] for i in range(len(prefix)-size))
        lo=79*size//720
        assert set(distribution)=={lo,lo+1}
        if size==6498:
            first_low=next(i for i in range(len(prefix)-size) if prefix[i+size]-prefix[i]==lo)
            assert first_low==286260
            print('First 6498-block with 712 rejections begins at',first_low)
        print('Sliding blocks',size,'frequencies',sorted(distribution.items()))
    print('All',last,'exponents agreed with the independent polynomial test.')
    return prefix[-1]

def notebooks(depth):
    """First enumerate all endings. Thereafter test every lift with ordinary binomial sums."""
    a=1<<1031
    west,east=214,290
    assert 19**242<a<19**243
    early=[n for n in range(361) if (count(n)-a)%361==0]
    assert early==[5+19*i for i in range(19)]
    expected={214+361*i for i in range(19)}|{290+361*i for i in range(19)}
    assert set(n for n in range(19**3) if (count(n)-a)%19**3==0)==expected
    m=361;W=[];E=[]
    for j in range(3,depth+1):
        for start,out in [(west,W),(east,E)]:
            prev=start
            candidates=[(count(prev+m*i)-a)%(m*361) for i in range(19)]
            assert all(y%(m*19)==0 for y in candidates)
            digit,=[i for i,y in enumerate(candidates) if y==0]
            out.append(digit)
            if out is W:west+=digit*m
            else:east+=digit*m
        m*=19
        assert west<m and east<m and west%361==214 and east%361==290
        assert (count(west)-a)%(19*m)==(count(east)-a)%(19*m)==0
    assert count(west)!=a and count(east)!=a
    h=(root/'prior'/'Sixteen.lean')
    if not h.exists():h=root.parent/'claim-window-prime-band'/'Sixteen.lean'
    H=json.loads(h.read_text().split('def fit16 : Tape :=')[1].splitlines()[1])
    assert (M*a)%19==15 and val(H,-3)%19==7 and (isqrt(M*a<<32)+1)%19==13
    print('Both paths',depth-2,'steps each, all',38*(depth-2),'candidate endings checked at this and the following precision.')
    print('Second reading mismatch at first digit. At row address 5, fit 7 and target 13.')
    return [W,E]

def main():
    ds=initials(42)
    motion(ds)
    failed=check_windows(ds)
    paths=notebooks(342)
    data=dict(digits=ds,paths=paths,failed=failed)
    raw=(json.dumps(data,indent=1)+'\n').encode()
    dest=root/'cells.json'
    if not dest.exists():
        with dest.open('xb') as f:f.write(raw)
    assert dest.read_bytes()==raw
    print('PASS survey and cells',len(raw))
if __name__=='__main__':main()
