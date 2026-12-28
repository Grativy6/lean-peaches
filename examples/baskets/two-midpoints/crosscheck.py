"""Check the two pinned tables, all possible triples and the wide direction screen."""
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

DECOY=(17,23,51)

def test(p,q,i):
    x=i*(p[0]-q[0])-1
    y=-i*(p[1]-q[1])-1
    return 1000*x+899*y<=0 or 1000*x+910*y<0

def screen(p):
    require(F(899,1000)<F(395,439)<F(91,100),'cut range')
    others=[i for i in range(62) if i not in Q]
    arcs=[{(a,b) for a in others for b in range(62) if test(p[a],p[b],s)} for s in [-1,1]]
    live=[[a for a in others if (a,peak) in arc] for arc,peak in zip(arcs,[57,11])]
    raw=[]
    ruled=[[],[]]
    n=0
    for abc in combinations(others,3):
        n+=1
        if all(pair in arcs[0] for pair in permutations(abc,2)):
            raw.append(abc)
            for j in range(2):
                if set(abc)<=set(live[j]):ruled[j].append(abc)
    require(n==30856 and raw==[DECOY,B] and ruled==[[B],[]],(n,raw,ruled))
    print('PASS',n,'triples. Pairwise direction test',raw,'after joint-side filter',ruled)
    for j,group in enumerate(live):
        print('Arm side',[-1,1][j],group)
        for row in B:
            require(not any(set(g)<=set(group)-{row} for g in raw),'missed deletion')
    require(test((-898,0),(0,1001),1),'closed bound')
    require(not test((911,0),(0,-999),1),'open bound')
    require(91*(9*640-5*149)>100*(5*640+9*149),'slope gate')
    require(F(3-F(1,5),1+3*F(1,5))<F(9,5),'negative branch')

def crossings(p):
    # This one line through rows 23 and 51 hits the whole alternative trio
    # with room to spare, but puts 11 and 57 strictly on opposite sides.
    def level(i):
        x,y=p[i];return 385*x-348*y-86352
    require([level(i) for i in DECOY]==[-49,0,0],'false trio')
    require([i for i in range(62) if 2*abs(level(i))<=733]==list(DECOY),'all hits')
    require(2*49<733*WIDTH and 2*level(11)<-733 and 2*level(57)>733,'crossing')
    print('PASS rows 17/23/51 on one supporting line, even at minimum width. Opposite Q sides',level(11),level(57))

if __name__=='__main__':
    common()
    source=data()
    validate(source)
    require(digest(ROOT/'examples/70-32.csv')=='1023acfd20b2134154b84120c0e23dd8c026095d0f24253339812652927db92e','CSV')
    print('PASS data order and coordinates')
    p=[x[:2] for x in source]
    screen(p)
    crossings(p)
