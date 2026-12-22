"""Regenerate and check the finite witnesses. Python 3.11+, no external packages."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json,sys
from math import comb
if not __debug__:raise RuntimeError('Enable Python checks')
ROOT=Path(__file__).resolve().parent
G=json.loads((ROOT/'witnesses.json').read_bytes())
P=[40320,25584,15980,-4340,3969,-1064,210,-20,1]
def row(k):return [k]+[0]*7
def shift(v):
    return [x-v[-1]*z for x,z in zip([0]+v[:-1],P)]
def mul(a,b):
    s=[0]*8
    for c in a[::-1]:
        s=[x+c*y for x,y in zip(shift(s),b)]
    return s
def ev(a,x):
    s=0
    for c in a[::-1]:s=s*x+c
    return s
def val(x):return (x&-x).bit_length()-1 if x else 10000
def seeds(B):
    # One representative for each class mod 8, lift from 2^7
    r=list(range(8))
    for j in range(7,B+5):
        r=[x if (ev(P,x)>>j)%2==0 else x+2**(j-4) for x in r]
    assert all(x%8==i and ev(P,x)%(2**(B+5))==0 for i,x in enumerate(r))
    return r

def Lsolve(A):
    # choose rows using a smallest-valuation pivot
    h,n=len(A),len(A[0])
    B=[[F(c) for c in r+[int(i==j) for j in range(h)]]for i,r in enumerate(A)]
    for i in range(n):
        k=min(range(i,h),key=lambda j:val(B[j][i].numerator)-val(B[j][i].denominator))
        B[i],B[k]=B[k],B[i]
        B[i]=[x/B[i][i]for x in B[i]]
        for j in range(h):
            if i!=j:B[j]=[x-B[j][i]*y for x,y in zip(B[j],B[i])]
    return [r[n:]for r in B]
def mod(x,M):return x.numerator*pow(x.denominator,-1,M)%M
def dot(x,y):return sum(a*b for a,b in zip(x,y))
M=2**20
C=2**18
W=M*8
S=seeds(104)
magic=pow(315,-1,2**104)
def read(w):
    v=val(w)
    assert 0<=v<=81
    c=(w>>v)%W
    e=0
    for b in range(20):
        if (pow(25,e,16<<b)-c*c)%(16<<b):e+=1<<b
    assert c%2 and w%(W<<v)==c<<v and pow(25,e,W)==c*c%W
    return v,e,c

def lean(x):
    if isinstance(x,tuple):return '⟨'+','.join(map(lean,x))+'⟩'
    if isinstance(x,list):
        use_lines=isinstance(x[0],list) or len(x)>8
        return '!['+(',\n  ' if use_lines else ',').join(map(lean,x))+']'
    return str(x)
def columns(x):return [r[j] for j in range(2)for r in x]
def adddef(name,typ,val):
    return 'def '+name+' : '+typ+' :=\n  '+lean(val)+'\n\n'
def solve(i,fix,extras,base):
    ix=[k for k in range(8)if k!=i]
    group=[columns([field[k]for k in ix]) for field in fix]
    A=list(map(list,zip(*group)))
    R=Lsolve(A)
    H=[[mod(t*x,M)for x in r]for t,r in [(4,r) for r in R[:11]]+[(1,R[-1])]]
    assert all(dot(r,s)%M==4*int(j==k) for j,r in enumerate(H)for k,s in enumerate(group))
    last=H[-1]
    compressed=[dot(last,columns(base[i]))%C]+[dot(last,columns([f[k] for k in ix]))%C for f in extras]
    mx=0
    for a,b,c in product(range(9),range(5),range(7)):
        p=(compressed[0]+compressed[1+a]+compressed[10+b]+compressed[15+c])%C
        assert p!=0
        mx=max(mx,val(p))
    return [list(zip(r[:7],r[7:]))for r in H],compressed,mx

def make():
    assert len(G)==32 and len(S)==8 and [x%8 for x in S]==list(range(8))
    assert all(mul(a,b)==row(m<<e)for m,e,a,b in G)
    assert all(m==1 for m,e,a,b in G[:11])
    for (m,t),(q,e,V,U) in zip([(m,t)for m in (9,5,7)for t in range(m)],G[11:]):
        assert m==q and ev(V,t)%m==0 and all((u*t-w)%m==0 for u,w in zip(U,shift(U)))
    patches=[(tuple(a),tuple(b),e)for m,e,a,b in G[:11]]
    corr=[(tuple(u),tuple(v),e)for m,e,v,u in G[11:]]
    fix=[[read(ev(a,x))for x in S]for a,_,_ in patches]
    extra=[[read(ev(u,x))for x in S]for u,_,_ in corr]
    base=[[read((x-y)*magic)for y in S if x!=y]for x in S]
    out='import Read8\nnoncomputable section\nnamespace Eight\n\n'
    H,L,V=zip(*(solve(i,fix,extra,base) for i in range(8)))
    for n,ty,x in [
      ('fixed','K → Patch',patches),('corr','Fin 21 → Patch',corr),
      ('fixRead','K → I → Reading',fix),('corrRead','Fin 21 → I → Reading',extra),
      ('baseRead','I → L → Reading',base),
      ('back','I → Back',list(H)),('codes','I → Fin 22 → ℕ',list(L))]:
        out+=adddef(n,ty,x)
    print('PASS 32 partners, 312 readings, 1056 matrix entries and 2520 nonzero tests')
    print('Maximum powers of two in the last coefficient by branch',V)
    return out+'end Eight\n'
def check():
    path=ROOT/'Data8.lean'
    out=make()
    if '--write' in sys.argv:
        with path.open('x',encoding='utf8',newline='\n') as stream:stream.write(out)
    assert path.read_text(encoding='utf8')==out
    assert lean(S).replace('\n  ','') in (ROOT/'Roots8.lean').read_text(encoding='utf8')
    assert str(magic) in (ROOT/'Read8.lean').read_text(encoding='utf8')
    wins=[]
    for n in range(32768):
        total=sum(comb(n,j)for j in range(9))
        assert ev(P,n)==40320*total
        if total.bit_count()==1:wins.append(n)
    assert wins==list(range(9))+[17]
    print('PASS exact small counts through 32767. Powers at',wins)
if __name__=='__main__':check()
