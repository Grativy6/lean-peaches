"""Transfer the target to the six reported values by rational elimination."""
from pathlib import Path
from fractions import Fraction as F
import json
from compare import run,stream,sha
K=Path(__file__).resolve().parent
# All three coordinates below are in twentieths. The common scale cancels.
points=[(90,0,0),(45,45,0),(72,0,36),(40,40,20),(80,20,-20)]
target=(0,0,180)
def row(p):
    x,y,z=p
    return [x*x,y*y,z*z,x*y,x*z,y*z]

def transfer(x,y):
    z=180-2*x-2*y
    coords=[*points,(x,y,z),target]
    table=[list(map(F,r)) for r in zip(*map(row,coords))]
    for i in range(6):
        top=next((j for j in range(i,6) if table[j][i]),None)
        if top is None:return None
        table[i],table[top]=table[top],table[i]
        table[i]=[v/table[i][i] for v in table[i]]
        for j in range(6):
            if j!=i:
                table[j]=[a-table[j][i]*b for a,b in zip(table[j],table[i])]
    out=[r[-1] for r in table]
    # Check each monomial independently of the elimination path.
    for *column,t in zip(*map(row,coords)):
        assert sum(a*b for a,b in zip(out,column))==t
    return out

def build():
    for x in range(40,91):
        for y in range(-5,46):
            z=180-2*x-2*y
            if 2*(x*x+y*y+z*z)>180*x:continue
            w=transfer(x,y)
            if w is None:
                yield x,y,z,0,0,0,0
                continue
            amp=sum(map(abs,w))
            plus=sum(1<<i for i,r in enumerate(w) if r>0)
            minus=sum(1<<i for i,r in enumerate(w) if r<0)
            yield x,y,z,amp.numerator,amp.denominator,plus,minus

def control(rows):
    for f,h in json.loads((K/'origin/pins.json').read_text())['inside'].items():
        assert sha((K/'origin'/f).read_bytes())==h,f
    assert stream(rows)==(K/'results/rows.txt').read_bytes()
    boundary=[r for r in rows if not r[4]]
    assert all(2*(x*x+y*y+z*z)==180*x for x,y,z,*_ in boundary)
    assert all((x,y) in {(s,t)for s,t,*_ in boundary}for x,y,z in points)
    assert transfer(80,0)==[32,0,50,0,0,-81]
    assert transfer(76,10)==[0,-F(64,5),F(33,2),F(27,2),F(99,5),-36]
    assert sum(map(abs,transfer(65,20)))==F(541,5)
    assert all(F(a,b)>F(493,5) for x,y,z,a,b,*_ in rows if b and (x,y)!=(76,10))
    print('PASS unique minimizer on grid, unbounded boundary',len(boundary),'finite',len(rows)-len(boundary))
    for step in [1,2,4,5,10,20]:
        options=[(F(a,b),x,y,z) for x,y,z,a,b,*_ in rows if b and x%step==y%step==0]
        if options:
            best=min(options)[0]
            print('Spacing',F(step,20),'count',len(options),'least',best,'where',
                  [(x,y,z)for cost,x,y,z in options if cost==best])
    print('PASS 163 at W, 541/5 at the centre, 493/5 off centre.')
    # Protect against a changed problem statement in the carried copy.
    package=json.loads((K/'game.json').read_text())
    assert package['rows']==[list(r) for r in rows]
    assert package['units']==20

spec=dict(run='Room A · #003 × #057 · Six noisy readings',date='27 Dec 2026',
 question='Where should a sixth meter go when all six reports can be wrong by one unit?',
 scope='One fixed homogeneous quadratic on real triples. Five fixed circle points and a movable sixth in the filled disk. Grid spacing 1/20 in x and y for the comparison.',
 python='Solve the six equations for interpolation weights as exact fractions. Add absolute weights and keep their signs.',
 rust='Use six explicit quadratic forms and evaluate all 64 signed corners of the report box. Keep the largest target and the signs fixed at every maximum.',
 shared='Same points, monomial order, plane, fixed error class and independent absolute bounds. Neither computation validates a real instrument.',
 finding='1,181 identical sites. The best location is the midpoint of C and E, with sharp amplification 493/5.',
 breakdown='1,165 finite prices and 16 unbounded boundary points. The old placement costs 163. The centre costs 541/5.',
 limits='The grid alone cannot certify the continuous optimum. Lean and Rocq prove uniqueness on the entire filled disk for equal unit errors.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,2)
