"""Check the table and reconstruct the conic from five exact positions."""
import csv,re
from fractions import Fraction as R
from math import gcd,lcm
from verify import ROOT,require,common,digest
def data():
    with (ROOT/'examples/70-32.csv').open(newline='') as f:
        rows=list(csv.reader(f))
    require(rows[0]==['x','y','left','right'] and len(rows)==63,'header or count')
    xs=[tuple(map(int,row)) for row in rows[1:]]
    require(len(set((x,y) for x,y,i,j in xs))==len(xs),'duplicate coordinate')
    require(all(len(set(v))==len(xs) and all(0<=i<377 for i in v)
                for v in zip(*[row[2:] for row in xs])),'site reuse')
    return xs

ORDER=[2,0,1,3,4,6,8,9,10,11,12,13,15,16,17,18,19,20,21,22,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,7,48,49,50,51,52,14,23,28,53,54,55,5,56,57,58,59,60,61]
def validate(xs):
    require(len(xs)==62 and sorted(ORDER)==list(range(len(xs))),'permutation')
    xs=[xs[i] for i in ORDER]
    def z(x):return str(x)+'%Z' if x>=0 else '('+str(x)+')%Z'
    l='def report : Field := ['+','.join(f'({x},{y})' for x,y,*_ in xs)+']'
    r='Definition report : Field := ['+';'.join(f'({z(x)},{z(y)})' for x,y,*_ in xs)+'].'
    for f,line in (('BentTrial.lean',l),('BentTrial.v',r)):
        s=(ROOT/('lean' if f.endswith('lean') else 'rocq')/'pinned'/f).read_text()
        require(s.splitlines().count(line)==1,'different positions '+f)
        require(not re.search(r'\b(sorry|admit|Admit|Admitted|axiom|Axiom|unsafe|native_decide|native_compute|extern|Abort|implemented_by)\b',s),f)

DECOY=(17,23,51)


def joint(r):
    w=1-R(497,1396)*r
    A,B,G,H=641-w,148+w,396-w,438+w
    L=308*A-379*B
    K=874*H+1078*G
    T=2*(A*H+B*G)
    return (G*L+A*K)/T,(H*L-B*K)/T

def row(p):
    x,y=p
    return [x*x,x*y,y*y,x,y,R(1)]

def fit(points):
    # Find a null vector of the evaluation matrix by exact row reduction.
    m=list(map(row,points))
    pivots=[]
    for j in range(6):
        pivot=next((i for i in range(len(pivots),len(m)) if m[i][j]),None)
        if pivot is None:continue
        n=len(pivots)
        m[n],m[pivot]=m[pivot],m[n]
        v=m[n][j]
        m[n]=[x/v for x in m[n]]
        for i,r in enumerate(m):
            if i!=n:m[i]=[x-r[j]*y for x,y in zip(r,m[n],strict=True)]
        pivots.append(j)
    if len(pivots)!=5:return len(pivots),[]
    free=next(j for j in range(6) if j not in pivots)
    q=[R(1)]*6
    for i,j in enumerate(pivots):q[j]=-m[i][free]
    scale=lcm(*(a.denominator for a in q))
    v=[int(a*scale) for a in q]
    g=gcd(*v)*(1 if next(x for x in v if x)>0 else -1)
    return 5,[x//g for x in v]

def main():
    common()
    source=data()
    validate(source)
    require(digest(ROOT/'examples/70-32.csv')=='1023acfd20b2134154b84120c0e23dd8c026095d0f24253339812652927db92e','input')
    print('PASS both formal input fields and original CSV')
    anchors=[(R(-379,2),R(154)),(R(437),R(-539)),(R(-891,4),R(483,4))]
    exact=[290,-1623,-245,-198825,274110,-131857839]
    for group in ([joint(R(i,4)) for i in range(5)],
                  [joint(R(i,1000000)) for i in range(5)],
                  anchors+[joint(R(0)),joint(R(1))]):
        require(fit(group)==fit(group[::-1])==(5,exact),'quadratic not recovered')
        require(fit(group[:4]+[group[0]])[0]==4,'duplicate')
        require(fit(group+[(R(0),R(0))])[0]==6,'off-curve point')
    print('PASS three five-point reconstructions including tightly clustered points. Rank 5, repeated-point rank 4, foreign-point rank 6.')
    print('Unique primitive coefficients',*exact)
    a,b,c,d,e,f=exact
    disc=b*b-4*a*c
    det4=4*a*c*f+b*d*e-a*e*e-c*d*d-b*b*f
    require((disc,det4)==(2918329,461153590352406),'nondegenerate signature')
    print('Discriminant',disc,'four times the conic determinant',det4)
    require(all(sum(k*u for k,u in zip(exact,row(p)))!=0 for p in [(R(0),R(0)),(R(542304780,disc),R(-163709175,disc))]),'center and origin')
    print('PASS center and origin excluded')
if __name__=='__main__':main()
