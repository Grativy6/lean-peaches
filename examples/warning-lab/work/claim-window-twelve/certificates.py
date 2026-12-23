"""Recompute the integer-coordinate identities and local tables from the supplied witnesses."""
from fractions import Fraction as F
import itertools,math,json,sys,re
from pathlib import Path
P=[479001600,312888960,173699712,-48306984,58206676,-23551110,7374191,-1508562,218823,-21450,1397,-54,1]
def row(k):return [k]+[0]*11
def shift(v):
    return [x-v[-1]*z for x,z in zip([0]+v[:-1],P)]
def mul(a,b):
    s=[0]*12
    for c in a[::-1]:
        s=[x+c*y for x,y in zip(shift(s),b)]
    return s
def ev(a,x):
    s=0
    for c in a[::-1]:s=s*x+c
    return s
def val(x):return (x&-x).bit_length()-1 if x else 10000
def inv(A):
    n=len(A)
    B=[[F(c) for c in r+[int(i==j) for j in range(n)]]for i,r in enumerate(A)]
    for i in range(n):
        k=next((j for j in range(i,n)if B[j][i]),None)
        if k is None:return None
        B[i],B[k]=B[k],B[i]
        B[i]=[x/B[i][i]for x in B[i]]
        for j in range(n):
            if i!=j:B[j]=[x-B[j][i]*y for x,y in zip(B[j],B[i])]
    return [r[n:]for r in B]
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

def seeds(B):
    r=[0]
    for d in range(1,21):
        r=[x for t in r for x in [t,t+2**(d-1)]if ev(P,x)%2**d==0]
    vs=[(x%1024, val(ev([j*P[j]for j in range(1,13)],x))) for x in r]
    assert len(set(vs))==12
    out=[]
    for x,v in sorted(set(vs)):
        for d in range(10+v,B+10):
            assert ev(P,x)%(2**d)==0
            if ev(P,x)%(2**(d+1)):x+=2**(d-v)
        out.append(x)
    return out
def basis():
 b=row(1);M=[]
 for j in range(12):
    p=3**(j//3)
    if j<7:M.append([F(y,p) for y in b])
    else:
        w=[0]*(j-7)+[0,-2,-1,-1,0,2,1,1]+[0]*(11-j)
        M.append([F(y+p*(((t-y)*pow(p,-1,5)+2)%5-2),5*p)for y,t in zip(b,w)])
    b=[x-j*y for x,y in zip(shift(b),b)]
 return M
B=basis()
I=inv(B)
def vec(a):
 return [dot(a,c) for c in zip(*I)]
def raw(v):
 return [dot(v,c) for c in zip(*B)]
def intvec(a):
 v=vec(a);assert all(x.denominator==1 for x in v),v;return [int(x)for x in v]
def geom(a,b):return intvec(mul(raw(a),raw(b)))
def q(t):
 return [sum(P[k]*t**(k-j-1)for k in range(j+1,13))for j in range(12)]
ROOT=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('Use Python with assertions enabled')
G=json.loads((ROOT/'witnesses.json').read_bytes())
def numerator(x):
 a=[c*135 for c in raw(x)]
 assert all(c.denominator==1 for c in a)
 return [int(c)for c in a]
def lean(x):
 if isinstance(x,tuple):return '⟨'+','.join(map(lean,x))+'⟩'
 if isinstance(x,list):return '!['+(',\n  ' if x and isinstance(x[0],list) else ',').join(map(lean,x))+']'
 return str(x)
def decl(n,t,x):
 return 'def '+n+' : '+t+' :=\n  '+lean(x)+'\n\n'
def save(name,s):
 path=ROOT/name
 if '--write' in sys.argv and not path.exists():
  with path.open('x',encoding='utf-8',newline='\n') as out:out.write(s)
 if path.read_text(encoding='utf8')!=s:raise ValueError(name)
def produceBasis():
 table=[[intvec(mul(a,b)) for b in B]for a in B]
 basic=[tuple(int(z*135)for z in a)for a in B]
 out='import Vectors12\nnamespace Twelve\n\n'
 out+=decl('atoms','I → E',basic)+decl('law','I → I → Poly',table)
 save('BasisData12.lean',out+'end Twelve\n')
 print('PASS 144 basis products')

M=C=2**20
W=2**23
S=seeds(416)
magic=pow(467775,-1,2**416)
rescale=pow(135,-1,2**416)
def read(w):
    v=val(w)
    assert 0<=v<=393
    c=(w>>v)%W
    e=0
    for b in range(20):
        if (pow(25,e,16<<b)-c*c)%(16<<b):e+=1<<b
    assert c%2 and w%(W<<v)==c<<v and pow(25,e,W)==c*c%W
    return v,e,c

def columns(x):return [r[j] for j in range(2)for r in x]
def solve(i,fix,extras,base):
    ix=[k for k in range(12)if k!=i]
    group=[columns([field[k]for k in ix]) for field in fix]
    A=list(map(list,zip(*group)))
    R=Lsolve(A)
    H=[[mod(t*x,M)for x in r]for t,r in [(1,r) for r in R[:17]]+[(1,R[-1])]]
    assert all(dot(r,s)%M==int(j==k) for j,r in enumerate(H)for k,s in enumerate(group))
    last=H[-1]
    compressed=[dot(last,columns(base[i]))%C]+[dot(last,columns([f[k] for k in ix]))%C for f in extras]
    mx=0
    for a,b,c,d in itertools.product(range(9),range(5),range(7),range(11)):
        p=(compressed[0]+compressed[1+a]+compressed[10+b]+compressed[15+c]+compressed[22+d])%C
        assert p!=0
        mx=max(mx,val(p))
    return [list(zip(r[:11],r[11:]))for r in H],compressed,mx


def correction(m,j,t):
    n,e,u,v=G[j]
    assert m==n
    a=intvec(mul(raw(u),[t,-1]+[0]*10))
    b=intvec(mul(raw(v),q(t)))
    assert all(x%m==0 for x in a+b)
    return ([x//m for x in a],[x//m for x in b])

def inputs():
    assert len(G)==49 and len(S)==12 and len(set(x%1024 for x in S))==12
    assert all(geom(u,v)==row(m<<e)for m,e,u,v in G)
    assert all(m==1 for m,e,u,v in G[:17])
    patches=[(u,v,e)for m,e,u,v in G[:17]]
    corr=[(u,v,e)for m,e,u,v in G[17:]]
    fix=[[read(ev(numerator(a),x)*rescale)for x in S]for a,_,_ in patches]
    extra=[[read(ev(numerator(u),x)*rescale)for x in S]for u,_,_ in corr]
    base=[[read((x-y)*magic)for y in S if x!=y]for x in S]
    H,L,V=zip(*(solve(i,fix,extra,base) for i in range(12)))
    return patches,corr,fix,extra,base,H,L,V

def produceData():
    patches,corr,fix,extra,base,H,L,V=inputs()
    out='import Read12\nnoncomputable section\nnamespace Twelve\nset_option maxRecDepth 16384\nset_option maxHeartbeats 12000000\n\n'
    for n,ty,x in [
      ('fixed','K → Patch',patches),('corr','Fin 32 → Patch',corr),
      ('adjust3','Fin 243 → Poly × Poly',[correction(243,17+t%9,t) for t in range(243)]),
      ('adjust5','Fin 25 → Poly × Poly',[correction(25,26+t%5,t) for t in range(25)]),
      ('adjust7','Fin 7 → Poly × Poly',[correction(7,31+t,t) for t in range(7)]),
      ('adjust11','Fin 11 → Poly × Poly',[correction(11,38+t,t) for t in range(11)]),
      ('fixRead','K → I → Reading',fix),('corrRead','Fin 32 → I → Reading',extra),
      ('baseRead','I → L → Reading',base),
      ('back','I → Back',list(H)),('codes','I → Fin 33 → ℕ',list(L))]:
        out+=decl(n,ty,x)
    print('PASS 49 partners, 286 adjustments, 720 readings, 3672 matrix entries and 41580 nonzero tests')
    print('Maximum powers of two in the last coefficient by branch',V)
    save('Data12.lean',out+'end Twelve\n')

def check():
    produceBasis()
    produceData()
    assert lean(S).replace('\n  ','') in (ROOT/'Roots12.lean').read_text(encoding='utf8')
    for k in [magic,rescale]:
        assert str(k) in (ROOT/'Read12.lean').read_text(encoding='utf8')
    wins=[]
    for n in range(40416):
        total=sum(math.comb(n,j)for j in range(13))
        assert ev(P,n)==math.factorial(12)*total
        if total.bit_count()==1:wins.append(n)
    assert wins==list(range(13))+[25]
    print('PASS exact counts through 4095. Powers at',wins)

if __name__=='__main__':check()
