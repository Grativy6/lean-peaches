"""Integral separating strips for all horizontal grid rows of the arc."""
from math import isqrt
import csv,re,json,hashlib,struct
from kernel import ROOT,require
from functools import cache
H=(290,-1623,-245,-198825,274110,-131857839)
E=(-284039262010000,-1070470000000000,-25440000000000000,5562384214312451800,-16143578182700000000,-5778266635398730000881)
def form(c,x,y,z):
 a,b,m,d,e,f=c
 return (a*x+b*y+d*z)*x+(m*y+e*z)*y+f*z*z
def mid(c,x,y,X,Y,z):
 a,b,m,d,e,f=c
 return 2*a*x*X+b*(x*Y+X*y)+2*m*y*Y+(d*(x+X)+e*(y+Y)+2*f*z)*z
def bounds(K):
 return (-86620651*K-500000)//1000000-1,(-86168726*K+500000)//1000000
def check(K,l,h,p,q,b):
 z=2*K*q
 y=q*(2*l+1);Y=q*(2*h+1)
 x=2*(p*l+b)+q;X=2*(p*h+b)+q
 if x<838*z or X+2>852*z or p<=0:return False
 for c in [H,E]:
    for t,sg in ((0,-1),(2,1)):
        if min(sg*form(c,x+t,y,z),sg*form(c,X+t,Y,z),sg*mid(c,x+t,y,X+t,Y,z))<=0:return False
 return True
S=10**14
@cache
def cut(K,v):
 y=2*v+1;z=2*K
 a=H[0];b=H[1]*y+H[3]*z
 c=form(H,0,y,z)
 return ((-b-2*a)*S+isqrt((b*b-4*a*c)*S*S))//(4*a)
def pick(K,l,h):
 u=cut(K,l);U=cut(K,h)
 if l==h:
    b=u//S-l*2
    if check(K,l,h,2,1,b):return (l,h,2,1,b)
    print("singleton failed",K,l,b)
    raise ArithmeticError
 w=h-l
 # A small candidate denominator often suffices.
 for q in range(1,min(4200,1+max(20,6*w))):
    p=(2*q*(U-u)+S*w)//(2*S*w)
    b=q*u//S-p*l
    if q*U//S-p*h!=b:continue
    if check(K,l,h,p,q,b):return (l,h,p,q,b)
def greedy(K):
    l,u=bounds(K)
    while l<=u:
        low=l;best=pick(K,l,l);n=1
        # Monotone feasibility. Each returned interval is independently rechecked.
        while 1:
            upper=min(l+n,u)
            z=pick(K,l,upper)
            if z is None:break
            best=z; low=upper
            if upper==u:break
            n*=3
        while low<upper-1:
            m=(low+upper)//2
            z=pick(K,l,m)
            if z is None:upper=m
            else:low=m;best=z
        yield best
        l=low+1

def read_table():
    result=[[]for _ in range(7)]
    with (ROOT/'examples/strips.csv').open() as f:
        for row in list(csv.reader(f))[1:]:
            n,*a=map(int,row);result[n].append(tuple(a))
    return result

def flatten(sheets):
    if len(sheets)==1:
        l,h,a,m,b=sheets[0]
        return f'(leaf {a} {m} {b})'
    j=len(sheets)//2
    return f'(join ({sheets[j-1][1]}) {flatten(sheets[:j])} {flatten(sheets[j:])})'

def verify_ledger(table):
    for lang,ext in [('lean','lean'),('rocq','v')]:
        text=(ROOT/lang/('Ledger.'+ext)).read_text()
        for n,z in enumerate(table):
            body=text.split(f'range{n} : Cover :=',1)[1].split('\n\n')[0].strip().rstrip('.')
            require(' '.join(body.split())==flatten(z),(lang,n))
        plain=(ROOT/lang/('Strips.'+ext)).read_text()
        for name,expected in [('original',H),('rival',E)]:
            body=plain.split(name+' : Curve :=')[1].split('\n\n')[0]
            require(tuple(map(int,re.findall(r'-?\d+',body)))==expected,name)
    print('PASS every integer and every binary split in both ledgers. Both coefficient vectors agree.')

def species(c):
    a,b,g,d,e,f=c
    return (b*b-4*a*g,4*a*g*f+b*d*e-a*e*e-g*d*d-b*b*f)
def probe(n):
    k=10**n;l,h=bounds(k)
    # Exact cut along each horizontal line by solving the original quadratic.
    # Verify both signs in both curves after taking the root estimate.
    least=[None,None,None,None]
    labels=bytearray()
    for v in range(l,h+1):
        i=cut(k,v)//S
        y=2*v+1;z=2*k
        labels.extend(struct.pack('<q',i))
        for j,c in enumerate((H,E)):
            x=2*i+1
            for e,val in enumerate((-form(c,x,y,z),form(c,x+2,y,z))):
                require(val>0,(n,v,i,j,e))
                ix=2*j+e;r=(val,i+e,v)
                if least[ix] is None or r<least[ix]:least[ix]=r
    return least,labels

def direct():
    out=[]
    for n in range(7):
        v,s=probe(n)
        out.append(dict(places=n,rows=len(s)//8,closest=[[str(x) for x in row]for row in v],
            sha=hashlib.sha256(s).hexdigest()))
        cut.cache_clear()
    return out

def validate():
    print('Original',*H,'discriminant,4det',*species(H))
    print('Ellipse',*E,'discriminant,4det',*species(E))
    require(species(H)[0]>0>species(E)[0] and all(species(q)[1] for q in [H,E]),'conics')
    for a,b,c,d,e,f in (H,E):
        require(min(2*a*x+b*y+d for x in (838,852) for y in (-89,-84))>0,'x derivative')
        require(max(2*c*y+b*x+e for x in (838,852) for y in (-89,-84))<0,'y derivative')
    table=read_table()
    verify_ledger(table)
    for n,t in enumerate(table):
        k=10**n
        require(t==list(greedy(k)),'fresh partition')
        l,h=bounds(k)
        require(t[0][0]==l and t[-1][1]==h,'coverage')
        for start,end,p,q,b in t:
            require(start==l and start<end and q>0 and check(k,start,end,p,q,b),'slab')
            l=end+1
        cut.cache_clear()
    v=direct()
    require(v==json.loads((ROOT/'examples/rows.json').read_text()),'labels')
    for n,d in enumerate(v):
        print(n,len(table[n]),'strips',d['rows'],'rows',d['sha'])
    print('PASS',sum(len(z) for z in table),'strips and',sum(z['rows']for z in v),'rows. No sign mismatch or zero vertex.')
    print('Independent arithmetic along the rows. The two formal proofs extend the signs over all times and all possible reports.')

if __name__=='__main__':validate()
