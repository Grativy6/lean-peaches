"""Integer arithmetic supporting the fourteen-swap study."""
from pathlib import Path
import math,re
P=[87178291200,57424792320,30605906304,-8346754416,11111159696,-5043110072,1793239448,-435638203,77889383,-10081071,947947,-62881,2821,-77,1]
der=[j*P[j] for j in range(1,15)]
odd=math.factorial(14)>>11
def ev(p,x):
    s=0
    for c in reversed(p):s=s*x+c
    return s
def val(z):return (z&-z).bit_length()-1 if z else 10**9
def endings():
    return [x for x in range(8192) if all(ev(der,x)%d or ev(P,x)%(8192*d)==0 for d in (256,512,1024,2048,4096))]
def seeds(bits):
    """Lift each of the twelve branches, retaining exactly bits low digits."""
    if bits < 13:raise ValueError("Need the 13-bit starting row")
    out=[]
    for x in endings():
        v=val(ev(der,x))
        d=1<<v
        k=13
        assert 8<=v<=12 and ev(P,x)%(d<<k)==0
        while k<bits:
            k=min(bits,2*k-v)
            m=1<<k
            x=(x-(ev(P,x)//d)*pow(ev(der,x)//d,-1,m))%m
            assert ev(P,x)%(d*m)==0
        out.append(x)
    return out

def check():
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    root=Path(__file__).resolve().parent
    src=(root/'Reach14.lean').read_text(encoding="utf8")
    tab=(root/'ARGUMENT.md').read_text(encoding="utf8")
    rows=re.findall(r'^\| (\d+) \| (\d+) \| ([\d,]+) \| (\d+) \|$',tab,re.M)
    assert [(int(i),int(x),int(y.replace(',','')),int(v))for i,x,y,v in rows]==[
        (i,x%8192,x%(1<<60),val(ev(der,x))) for i,x in enumerate(seeds(72))]
    for width in (72,712,4110):
        # The middle table uses extra guard digits.
        match=re.search('def seed'+str(700 if width==712 else width)+r'.+?!\[(.*?)\]',src,re.S)
        assert [int(x) for x in match.group(1).split(',')]==seeds(width)
    print("PASS twelve human table rows and all three lifts")
    S=seeds(4110)
    for n,goal in [(0,99899492),(1,7978065)]:
        a=math.prod(n-x for x in S); v=val(a)
        m=1<<(36-v)
        assert ev(P,n)%(1<<v)==0 and ((ev(P,n)>>v)*pow(a>>v,-1,m))%m==goal
    values=[]
    for n in range(4096):
        total=sum(math.comb(n,j)for j in range(15))
        assert ev(P,n)==math.factorial(14)*total
        if total.bit_count()==1:values.append(n)
    assert values==list(range(15))+[29]
    print("PASS quadratic remainders, polynomial and exact small counts")

if __name__=="__main__":check()
