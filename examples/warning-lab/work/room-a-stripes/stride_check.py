"""Independent integer controls for the width formulas and the
two unequal-length orders. These do not enumerate large root sets.
Only --record writes, with exclusive creation.
"""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
import sys,json

HERE=Path(__file__).resolve().parent
R=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=R/'stride-check.json'


def require(test,why):
    if not test:raise ArithmeticError(why)


def order(x):
    return (x&-x).bit_length()-1 if x else None


def inspect(m,b,j,t):
    n=t<<m
    i=b+1+j
    require(n>0 and order(n)==m and max(b,j)<1<<m,'scope')
    # Evaluate the original weight first, without differencing or a
    # binomial quotient. Compare to the independently factored form.
    error=(-2)**i*comb(n+b,i)*i*comb(i-1,b)+(-1)**b*2**i*n
    left=comb(n+b,b)
    right=(-1)**j*comb(n-1,j)
    residual=left*right-1
    require(error==(-1)**(b+1)*2**i*n*residual,'identity')
    amount=order(residual)
    require(order(error)==(None if amount is None else amount+m+i),'scaling')
    near=min(b,j)
    if near:
        top=near.bit_length()-1
        common=comb(n+near,near)*(-1)**near*comb(n-1,near)
        square=2*(m-top)
        require(order(common-1)==square,'central')
    else:common,square=1,None
    if b==j:linear=None
    else:
        r=(b^j).bit_length()-1
        linear=m-r
        require(order(left*right-common)==linear,'off-center')
    if b==j==0:
        require(error==0,'first')
        kind='exact'
    elif square is None or (linear is not None and linear<square):
        require(amount==linear,'linear')
        kind='linear'
    elif linear is None or square<linear:
        require(amount==square,'quadratic')
        kind='quadratic'
    else:
        require(amount is None or amount>square,'tie')
        kind='tie'
    if i<1<<m:
        require(amount is None or amount>=m-i.bit_length(),'width')
    return [m,b,j,t,kind,linear,square,amount,order(error)]


def limits(m):
    require(m>=91,'range')
    # Find the multiplier bit exponent by dividing out the exact
    # product-test factor. No floating point logarithms are used.
    a=1<<(m.bit_length()-1)
    divisor=1024*a**3
    shift=divisor.bit_length()-1
    reach=m-shift
    require(divisor==1<<shift and reach==m-3*(m.bit_length()-1)-10,'width')
    g=m.bit_length()+2
    d=g+3
    require(d*(d+1)//2+d<m and 6*g<m and 4*m<1<<g,'scale')
    return [m,g,shift,reach,m//3]


def verify():
    counts=Counter()
    hist=Counter()
    best=None
    digest=sha256()
    for m in range(1,13):
        for b in range(min(33,1<<m)):
            for j in range(min(33,1<<m)):
                for t in range(1,16,2):
                    v=inspect(m,b,j,t)
                    digest.update((json.dumps(v,separators=(',',':'))+'\n').encode())
                    counts[v[4]]+=1
                    if v[4]=='tie':
                        require(v[7] is not None,'exact tie')
                        bonus=v[7]-v[5]
                        hist[str(bonus)]+=1
                        if best is None or bonus>best[7]-best[5]:best=v
    sample=[inspect(4,4,5,t) for t in range(1,16,2)]
    boundary=[limits(m) for m in [91,127,128,129,255,256,512,1024,4096,65536,262144,1000000]]
    for m in range(91,1000001):limits(m)
    # Spot checks of very large shifts at both the starting width
    # and the largest permitted multiplier. The actual order of n
    # changes when the multiplier is even.
    large=[]
    for m in [91,128,1024,262144]:
        for r in [m,m+limits(m)[3]]:
            for b,j in [(0,4),(1,1),(1,3)]:
                large.append(inspect(r,b,j,1))
    inputs=[HERE/n for n in ['stride_check.py','FromNinetyOne.lean','TwinWeight.lean',
                              'TwinProducts.lean','TwinOrders.lean','PoleDigits.lean']]
    return dict(scope='Integer arithmetic on weight corrections and formula widths. No large root searches.',
        tests=sum(counts.values()),counts=dict(counts),tieExtra=dict(hist),highest=best,digest=digest.hexdigest(),
        correctionColumns=['m','b','otherLength','oddFactor','kind','linear','quadratic','residual','fullError'],
        sample=sample,large=large,limitColumns=['m','g','bitsHeldBack','new','old'],
        boundary=boundary,widthRange=[91,1000000],
        sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest() for f in inputs})


if __name__=='__main__':
    report=verify()
    require(json.loads(json.dumps(report))==report,'format')
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:f.write(json.dumps(report,indent=2)+'\n')
    elif not sys.argv[1:]:require(json.loads(OUT.read_bytes())==report,'receipt changed')
    else:require(sys.argv[1:]==['--probe'],'usage')
    print(report['tests'],report['counts'],report['tieExtra'],report['highest'])
    print(report['boundary'])
