"""Rebuild the common grid for simultaneous measurements of a single point."""
from math import isqrt
from kernel import ROOT,require
import csv,re,json,hashlib,struct
from functools import cache
H=(290,-1623,-245,-198825,274110,-131857839)
E=(-217965913270000,-2625740000000000,-36910000000000000,7903944368324118600,-23137869563400000000,-8435200618331819340687)
def form(c,x,y,z):
 a,b,m,d,e,f=c
 return (a*x+b*y+d*z)*x+(m*y+e*z)*y+f*z*z
def mid(c,x,y,X,Y,z):
 a,b,m,d,e,f=c
 return 2*a*x*X+b*(x*Y+X*y)+2*m*y*Y+(d*(x+X)+e*(y+Y)+2*f*z)*z
def bounds(K):
 return -173241303,-172337451
def check(K,l,h,p,q,b):
 z=K*q
 y=q*l;Y=q*h
 x=p*l+b;X=p*h+b
 if x<838*z or X+1>852*z or p<=0:return False
 for c in [H,E]:
    for t,sg in ((0,-1),(1,1)):
        if min(sg*form(c,x+t,y,z),sg*form(c,X+t,Y,z),sg*mid(c,x+t,y,X+t,Y,z))<=0:return False
 return True
S=10**14
@cache
def cut(K,v):
 y=v;z=K
 a=H[0];b=H[1]*y+H[3]*z
 c=form(H,0,y,z)
 return ((-b)*S+isqrt((b*b-4*a*c)*S*S))//(2*a)
def pick(K,l,h):
 u=cut(K,l);U=cut(K,h)
 if l==h:
    b=u//S-l*2
    if check(K,l,h,2,1,b):return (l,h,2,1,b)
    raise ArithmeticError(('single row',l))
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

GRID=2000000
def read_table():
    with (ROOT/'examples/strips.csv').open() as f:
        return [tuple(map(int,row))for row in list(csv.reader(f))[1:]]
def flatten(sheets):
    if len(sheets)==1:
        l,h,a,m,b=sheets[0]
        return f'(leaf {a} {m} {b})'
    j=len(sheets)//2
    return f'(join ({sheets[j-1][1]}) {flatten(sheets[:j])} {flatten(sheets[j:])})'


def verify_ledger(table):
    for lang,ext in [('lean','lean'),('rocq','v')]:
        text=(ROOT/lang/('Fence.'+ext)).read_text()
        for i in range(8):
            z=table[len(table)*i//8:len(table)*(i+1)//8]
            body=text.split(f'range{i} : Cover :=',1)[1].split('\n\n')[0].strip().rstrip('.')
            require(' '.join(body.split())==flatten(z),(lang,i))
        plain=(ROOT/lang/('Lattice.'+ext)).read_text()
        for name,expected in [('original',H),('rival',E)]:
            body=plain.split(name+' : Curve :=')[1].split('\n\n')[0]
            require(tuple(map(int,re.findall(r'-?\d+',body)))==expected,name)
    print('PASS both coefficient vectors and all binary splits in both proof books.')

def species(c):
    a,b,g,d,e,f=c
    return (b*b-4*a*g,4*a*g*f+b*d*e-a*e*e-g*d*d-b*b*f)
def direct():
    k=GRID;l,h=bounds(k);least=[None]*4
    labels=bytearray()
    for v in range(l,h+1):
        i=cut(k,v)//S
        labels.extend(struct.pack('<q',i))
        for j,c in enumerate([H,E]):
            for u,val in enumerate([-form(c,i,v,k),form(c,i+1,v,k)]):
                require(val>0,(i,v,c))
                ix=j*2+u;row=val,i+u,v
                if least[ix] is None or row<least[ix]:least[ix]=row
    cut.cache_clear()
    return dict(rows=len(labels)//8,nearest=[[str(a)for a in row]for row in least],sha=hashlib.sha256(labels).hexdigest())
def validate():
    book=read_table();verify_ledger(book)
    require(len(book)==1164 and list(greedy(GRID))==book,'fresh strips')
    l,h=bounds(GRID)
    for start,end,p,q,b in book:
        require(start==l and l<end and q>0 and check(GRID,l,end,p,q,b),'coverage')
        l=end+1
    require(l==h+1,'last row')
    cut.cache_clear()
    for c in [H,E]:
        a,b,d,e,f,g=c
        require(min(2*a*x+b*y+e for x in (838,852) for y in (-89,-84))>0,'gradient x')
        require(max(2*d*y+b*x+f for x in (838,852) for y in (-89,-84))<0,'gradient y')
        print('Discriminant and four times determinant',*species(c))
    require(species(H)[0]>0>species(E)[0] and species(H)[1]*species(E)[1]!=0,'shape')
    stats=direct()
    require(json.loads((ROOT/'examples/rows.json').read_text())==stats,'direct root checks')
    print('PASS',len(book),'strips,',stats['rows'],'integer rows',stats['sha'])
    old=(-284039262010000,-1070470000000000,-25440000000000000,5562384214312451800,-16143578182700000000,-5778266635398730000881)
    wrong=[]
    for v in range(bounds(GRID)[0],bounds(GRID)[1]+1):
        i=cut(GRID,v)//S
        if not form(old,i,v,GRID)<0<form(old,i+1,v,GRID):wrong.append(v)
    require(len(wrong)==7,'control')
    print('The previous rival misses this stronger test in seven rows',wrong)
    print('This finer grid covers all required cuts and extra cuts. Failure on an extra cut alone cannot disprove agreement at the required ones.')

if __name__=='__main__':validate()
