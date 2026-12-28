"""Check the two pinned tables, all possible triples and the narrow direction certificate."""
import csv,re
from fractions import Fraction as F
from itertools import combinations,permutations
from verify import ROOT,require,common,digest
Q=(2,11,22,57)
B=(54,56,61)
WIDTH=F(899,1396)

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

def edges(points,w):
    """Intersect all m*(dx-w) <= dy+w inequalities with 0 <= m <= 439/395."""
    lo,hi=F(0),F(439,395)
    for (x,y),(u,v) in permutations(points,2):
        a=x-u-w
        b=y-v+w
        if a>0:hi=min(hi,b/a)
        elif a<0:lo=max(lo,b/a)
        elif b<0:return None
        if lo>hi:return None
    return hi

def triangle(p,q):
    """Conservative ordered comparison on [8997/10000,9014/10000)."""
    a=10000*(p[0]-q[0]-1)
    b=q[1]-p[1]-1
    return a+8997*b<=0 or a+9014*b<0

def audit(pts):
    allowed=[i for i in range(len(pts)) if i not in Q]
    edgeset={(i,j) for i,j in permutations(allowed,2) if triangle(pts[i],pts[j])}
    require(F(8997,10000)<F(395,439)<F(551917,612347)<F(9014,10000),'arc')
    candidates=[]
    ran=0
    tally={F(1):[],WIDTH:[]}
    for group in combinations(allowed,3):
        ran+=1
        g=[pts[i] for i in group]
        if all(x in edgeset for x in permutations(group,2)):candidates.append(group)
        for w,values in tally.items():
            value=edges(g,w)
            if value is not None:values.append((value,group))
    require(ran==30856 and candidates==[B],(ran,candidates))
    print('PASS direction screen on 58 remaining points,',ran,'triples, unique candidate',B)
    for w,expected,slope in [(F(1),16,F(439,395)),(WIDTH,7,F(612347,551917))]:
        values=tally[w]
        require(len(values)==expected and max(values)[0]==slope and
                [g for top,g in values if top==slope]==[B],(w,values))
        print('PASS width',w,'positive or horizontal, under prior ceiling,',len(values),'triples, best slope',slope)
    # The wide endpoint is included, the far end of the interval excluded.
    require(triangle((-8996,0),(0,10001)),'closed end')
    require(not triangle((9015,0),(0,-9999)),'strict end')
    require(edges([(0,0),(0,1),(0,2)],F(1,2)) is None,'vertical miss')
    require(edges([(0,0),(2,0),(4,0)],F(1))==F(1,3),'horizontal')
    print('PASS interval endpoint and small slope controls')

if __name__=='__main__':
    common()
    source=data()
    validate(source)
    require(digest(ROOT/'examples/70-32.csv')=='1023acfd20b2134154b84120c0e23dd8c026095d0f24253339812652927db92e','CSV')
    print('PASS the 62 original rows and Lean/Rocq field permutation')
    audit([x[:2] for x in source])
