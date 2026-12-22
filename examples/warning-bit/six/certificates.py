"""Exact integer checks for six swaps. No external arithmetic package."""
from itertools import combinations,product
from fractions import Fraction as F
from pathlib import Path
from math import comb
if not __debug__:raise RuntimeError("Checks require Python without -O")
P=[720,444,304,-75,55,-9,1]
def val(x):
    return (x&-x).bit_length()-1 if x else 100000
def evalp(a,x):
    m=0
    for v in reversed(a):m=m*x+v
    return m
def f(x):return evalp(P,x)
def row(a):
    return list(a)+[0]*(6-len(a))
def add(a,b):return [x+y for x,y in zip(a,b)]
def scale(k,a):return [k*x for x in a]
def mul(a,b):
    t=[0]*11
    for i,x in enumerate(a):
        for j,y in enumerate(b):t[i+j]+=x*y
    for i in range(10,5,-1):
        for j,x in enumerate(P[:-1]):t[i+j-6]-=x*t[i]
    return t[:6]
def power(a,k):
    r=row([1])
    for i in range(k):r=mul(r,a)
    return r
def lin(c):return row([c,-1])
def recip(c):
    # (f(c)-f(X))/(c-X)
    q=[sum(P[k]*c**(k-j-1) for k in range(j+1,7)) for j in range(6)]
    assert mul(lin(c),q)==row([f(c)])
    return scale(F(1,f(c)),q)
FIX=[
[[2,0,0,0,0,0],1,[1,0,0,0,0,0]],
[[2,1,1,0,0,0],11,[1744,652,-228,169,-28,3]],
[[-4644952,2599338,-1006625,146105,-11535,-123],38,[-23272,-12258,3915,-6595,1525,-147]],
[[36644,33932,11755,-11775,2185,-197],38,[-11558224,-3012908,848500,-864345,148180,-17227]],
[[222909616,-1343442348,499151860,-199294905,29817940,-2776427],38,[-188816,-161148,-110660,-685,-10730,-457]],
[[-2360099356,-441675428,119725875,-146779095,25269985,-2884637],25,[-162872,-244574,-182665,-61045,-8835,-6881]],
[[9063056,4792924,3125660,-1395715,229860,-16449],51,[1267552408,596807998,-203247765,135157205,-22108715,2344437]],
[[31448,115470,85811,38317,-8947,1293],19,[1216,1572,-1088,419,-104,9]]]
for a,e,b in FIX:assert mul(a,b)==row([1<<e])
def ratios(t):
    # Match each of the two residue multisets (mod 3 and mod 5).
    for a,c,h in product(range(-3,7),repeat=3):
        if (t-a)%3 or (t-c)%5 or (h-c)%3 or (h-a)%5:continue
        yield a,c,h
def scaled(t,a,c,h):
    w=power(mul(mul(lin(h),recip(a)),recip(c)),4)
    coeff=[scale(3*comb(4,i)*15**i,mul(w,power(lin(t),4-i))) for i in range(5)]
    d=max(val(x.denominator) for z in coeff for x in z)
    coeff=[scale(1<<d,z) for z in coeff]
    assert all(x.denominator==1 for z in coeff for x in z)
    coeff=[[int(x) for x in z] for z in coeff]
    for u in range(3):
        assert all(evalp(v,u)%3==0 for v in zip(*coeff))
    return d,coeff
def best(t):
    return min((scaled(t,*l)[0],l) for l in ratios(t))
def seeds(B):
    roots=[0]
    for d in range(1,B+6):
        roots=[x+b*2**(d-1) for x in roots for b in [0,1] if f(x+b*2**(d-1))%2**d==0]
    s=sorted(set(x%2**(B+1) for x in roots),key=lambda x:x%32)
    assert len(s)==6
    return s
def invert(A):
    B=[[F(c) for c in row+[int(i==j) for j in range(9)]] for i,row in enumerate(A)]
    for i in range(9):
        pivot=next((j for j in range(i,9) if B[j][i]),None)
        if pivot is None:return None
        B[i],B[pivot]=B[pivot],B[i]
        B[i]=[x/B[i][i] for x in B[i]]
        for j in range(9):
            if i!=j:
                B[j]=[x-B[j][i]*y for x,y in zip(B[j],B[i])]
    return [r[9:] for r in B]

def makepatch(t):
    d,(a,c,h)=best(t)
    _,coeff=scaled(t,a,c,h)
    b=[scale(2**(26-d),r) for r in coeff]
    b[1]=add(b[1],b[3])
    for i in (0,1,2,4):
        assert all(v%3==0 for v in b[i])
        b[i]=[v//3 for v in b[i]]
    for u in (-3,-1,0,1,2,3):
        z=form(b,u)
        assert mul(z,power(mul(lin(a),lin(c)),4))==scale(2**26,power(mul(lin(t+15*u),lin(h)),4))
    assert all(f(k)==45*2**val(f(k)) for k in (a,c,h))
    return (a,c,h,val(f(a)),val(f(c)),val(f(h)), *map(tuple,b))

def form(b,u):
    v=(u**3-u)//3
    return [a+j*u+k*u**2+y*v+e*u**4 for a,j,k,y,e in zip(*b)]

def lean(x):
    if isinstance(x,list):return '!['+','.join(map(lean,x))+']'
    if isinstance(x,tuple):return '⟨'+','.join(map(lean,x))+'⟩'
    return str(x)
def data():
    s=seeds(76)
    assert [x%32 for x in s]==[3,4,5,6,10,13]
    assert [x%65536 for x in s]==[11939,13892,30501,40838,37994,61453]
    d=[2**val(evalp([i*c for i,c in enumerate(P)][1:],x)) for x in s]
    assert d==[4,4,16,8,8,16]
    assert all(f(x)%2**77==0 for x in s)
    pat=[makepatch(t) for t in range(15)]
    return s,d,pat
def genrows(pat):
    return dict(fixed=lean([tuple(a) for a,_,_ in FIX]), partner=lean([tuple(b) for _,_,b in FIX]),
                exponent=lean([v for _,v,_ in FIX]), patch=lean(pat))
M=2**11
W=2**14
LOG={pow(25,j,W):j for j in range(M)}
assert len(LOG)==M
def branch(s,pat,i,t):
    rep=(s[i]-t)*((14*2**72+1)//15)
    b=pat[t][6:]
    gs=[g for g,_,_ in FIX]+[form(b,rep)]
    vals=[[evalp(g,y) for g in gs] for k,y in enumerate(s) if k!=i]
    v=[[val(x) for x in r]for r in vals]
    c=[[(x>>d)%W for x,d in zip(r,j)] for r,j in zip(vals,v)]
    e=[[LOG[z*z%W] for z in r]for r in c]
    assert max(map(max,v))<=58
    for k in range(5):
        for j in range(9):
            a,d,u,z=vals[k][j],v[k][j],c[k][j],e[k][j]
            assert a%(W<<d)==u<<d and u%2==1 and u*u%W==pow(25,z,W)
    rows=[row for pair in zip(v,e) for row in pair]
    q=None
    for skip in range(10):
        inv=invert(rows[:skip]+rows[skip+1:])
        if inv and all(val(x.denominator)<11 for r in inv for x in r):
            def mod(x):
                y=x*1024
                return y.numerator*pow(y.denominator,-1,M)%M
            q=[[mod(x) for x in r] for r in inv]
            for r in q:r.insert(skip,0)
            break
    assert q is not None,(i,t)
    for a in range(9):
        for b in range(9):
            assert sum(q[a][k]*rows[k][b] for k in range(10))%M==1024*int(a==b)
    left=[list(zip(r[::2],r[1::2]))for r in q]
    return v,e,c,left

def tables(s,pat):
    return [[branch(s,pat,i,t) for t in range(15)]for i in range(6)]

def tabledata(tab):
    return {name:lean([[cell[i] for cell in r] for r in tab]) for i,name in enumerate(['vtab','etab','ctab','back'])}
def check():
    root=Path(__file__).resolve().parent
    s,d,pat=data()
    def same(m,k,v):
        text=(root/(m+'.lean')).read_text(encoding='utf8')
        part=text.split('def '+k+' :',1)[1].split(':=',1)[1].split('\n\n',1)[0].split('\n'+'def ',1)[0]
        assert ''.join(part.split())==v,(m,k)
    for k,x in genrows(pat).items():same('Generators6',k,x)
    same('Roots6','seed',lean(s))
    same('Roots6','divi',lean(d))
    ta=tables(s,pat)
    for k,x in tabledata(ta).items():same('Data6',k,x)
    print("PASS 6 seeds, 8 fixed partners, 15 quotient formulas, 4050 readings, 7290 left inverse entries")
    rows=[0]
    for n in range(65536):
        num=sum(comb(n,k) for k in range(7))
        assert f(n)==720*num
        if n and num.bit_count()==1:rows.append(n)
    assert rows==[0,1,2,3,4,5,6,13]
    print("PASS direct comparison through 65535 runs. Power counts at",rows)
    return s,pat,ta

if __name__=='__main__':check()
