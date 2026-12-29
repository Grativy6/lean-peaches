"""Try the size, integrality and extra-bit tests separately."""
from functools import cache


def v(x):
    assert x
    return (x & -x).bit_length()-1


@cache
def root(c,d):
    # Odd branch 1 modulo 4. A flip at j-1 controls square bit j.
    x = 1
    for j in range(3,520):
        if (c*x*x+d)>>j & 1:
            x += 1<<(j-1)
    assert v(c*x*x+d)>=520
    return x


def nearest(c,d,n):
    x = root(c,d)%(1<<n)
    return min(x,(1<<n)-x)


def pieces(x):
    assert 0<=x<1<<512
    return [(x>>(64*j))%2**64 for j in range(8)]


def read19(m,u):
    # Backward fraction recurrence from the sample-19 exhibit, with
    # enough spare places to clear every denominator including 19.
    a = 19+(u<<(m+17))//5
    k = 1+((u+(1<<(m-4)))<<m)
    end = 4*m-2
    cost = sum(v((j+1)*(a-j)) for j in range(end+1))
    mod = 1<<(cost+2*m)
    num,den = 0,1
    for j in range(end,-1,-1):
        num = ((j+1)*den-2*(k-j)*(a-j)*num)%mod
        den = (j+1)*(a-j)*den%mod
    assert v(den)==cost and num
    return v(num)-cost


MODS = [9,25,11,61,73,7,109,13,151]


def cases(i):
    if i==129:
        return [(m,) for m in range(256,512)]
    if i==132:
        return [(m,) for m in range(28,487)]
    if i==134:
        return [(j,e) for j in range(1,46112) if (j-54351)%512==0 for e in range(90)]
    if i==142:
        return [(m,) for m in range(28,121)]
    raise ValueError(i)


@cache
def allowed(d,n):
    base = pow(2,n,d)
    inv = pow(base*base,-1,d)
    return {(201601*u*u+678226*base*u+6735)*inv%d for u in range(d)}


def solve(i,q):
    m = q[0]
    if i==129:
        u = nearest(206538059723,765765,m-13)
        assert v(206538059723*u*u+765765)>=m-12
        size = (2**19-20)*u < 20<<(m-4)
        whole = size and u%5==0
        return [int(size),int(whole),read19(m,u) if whole else 0,*pieces(u)]
    if i==132:
        u = nearest(449,15,m-2)
        if 15*u>=1<<(m-2):
            return [0]
        y = root(449,15)
        if y%(1<<(m-2))!=u:
            y = -y
        # Count matched digits before the first mismatch. Only up to
        # demand m-4 is relevant. The upper root digits are known through 518.
        tail = y>>(m-2)
        matches = v(201601*tail-339113)
        assert matches+m-2<519
        return [1,matches,int(matches>m-4),*pieces(u)]
    if i==134:
        j,e = q
        return [int((j-54351)%1024==0),
                sum((j%d in allowed(d,e))<<idx for idx,d in enumerate(MODS))]
    if i==142:
        b = 1<<(m-6)
        y = nearest(16368508691,45045,m-6)
        pair = [b+y,2*b-y]
        w = 1<<(m-(m.bit_length()-1))
        tag = [(8*b+z)%w for z in pair]
        assert all((16368508691*t*t+45045)%(2*b)==0 for t in pair)
        return [*pair,*tag,pair[0 if 2*tag[0]>=w else 1],pair[1 if 2*tag[1]>=w else 0]]
    raise ValueError(i)


def inspect(i,rows):
    if i==129:
        possible = [(m,v[2]) for (m,),v in rows if v[0]]
        live = [(m,c) for m,c in possible if c]
        assert len(possible)==13 and len(live)==3 and all(c<2*m for m,c in live)
        return "Thirteen short offsets pass the square test. Ten fail division by five. The remaining widths " + ", ".join(str(m) for m,_ in live) + f" miss their required orders by at least {min(2*m-c for m,c in live)} bits."
    if i==132:
        live = [(v[1],m) for (m,),v in rows if v[0]]
        assert live and all(v[2]==0 for _,v in rows if v[0])
        best = max(x for x,_ in live)
        first = min(m for x,m in live if x==best)
        return f"Of {len(rows)} widths, {len(live)} have a short sign. The longest match is {best} digits, first at width {first}. None reaches the required depth."
    if i==134:
        assert sum(v[0] for _,v in rows)==4050 and not any(v==[1,511] for _,v in rows)
        assert dict(rows)[6735,0]==[0,511]
        return "All 45 ten-bit candidates fail at least one odd test at every phase. With nine bits, 6,735 passes all nine at phase zero."
    if i==142:
        assert all(a<b and a+b==3<<(m-6) and y!=z and (t==u)==(m>=64)
                   and (m<64 or t==(a if y>z else b))
                   for (m,),(a,b,y,z,t,u) in rows)
        assert dict(rows)[32,]==[70013901,131312691,70013901,131312691,70013901,131312691]
        return "At 32 both residues are high. Reversing the input reverses the chosen sign. From 64 through 120 both orders pick the same higher residue."
    raise ValueError(i)
