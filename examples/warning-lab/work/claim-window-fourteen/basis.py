"""Exact rational arithmetic for the degree-fourteen order."""
from arithmetic import *
from fractions import Fraction as F
import itertools,math,json,sys,re
from pathlib import Path

def row(k):return [k]+[0]*13
def shift(v):
    return [x-v[-1]*z for x,z in zip([0]+v[:-1],P)]
def mul(a,b):
    s=[0]*14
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


def basis():
 M=[]
 for j in range(14):
    q=3**max(0,(j-2)//3)
    b= row(0)
    if j<5:b[j]=1
    else:
        b[:3]=[8,7,1]
        for h in range(j-2):b=[z-h*y for z,y in zip(shift(b),b)]
    if j>=7:
        w=row(0)
        w[j]=1;w[j-6]=-1
        b=[x+q*(((y-x)*pow(q,-1,7)+3)%7-3)for x,y in zip(b,w)]
        q*=7
    if j>=9:
        w=row(0)
        w[j-9:j-9+6]=[0,-1,0,0,0,1]
        for y in ([3,0,1],[3,3,1]):
            w=mul(w,y+[0]*11)
        b=[x+q*(((y-x)*pow(q,-1,5)+2)%5-2)for x,y in zip(b,w)]
        q*=5
    M.append([F(a,q)for a in b])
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
def ii(a):
 m=[];z=a
 for _ in range(14):m.append(z);z=shift(z)
 return inv(m)[0]
def norm2(a):
 v=vec(a)
 d=max(val(x.denominator) for x in v)
 return d,intvec([t*2**d for t in a])
def q(t):
 return [sum(P[k]*t**(k-j-1)for k in range(j+1,15))for j in range(14)]
ROOT=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('Use Python with assertions enabled')

def numerator(x):
 a=[c*945 for c in raw(x)]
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
 basic=[tuple(int(z*945)for z in a)for a in B]
 out='import Vectors14\nnamespace Fourteen\n\n'
 out+=decl('atoms','I → E',basic)+decl('law','I → I → Poly',table)
 save('BasisData14.lean',out+'end Fourteen\n')
 print('PASS 196 basis products')


if __name__=='__main__':produceBasis()
