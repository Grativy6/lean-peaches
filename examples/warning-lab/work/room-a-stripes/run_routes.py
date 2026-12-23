"""Trace every transfer from 10 and 18 in the original finite census.
Only use the old census after computing each local prediction.
"""
from pathlib import Path
import json,sys
from collections import Counter
from hashlib import sha256
from local import Census
import local
import parity_check as product
from run_family import classify,ROOT,need

HERE=Path(__file__).resolve()
SOURCE=HERE.with_name('RunPaths.lean')
OUT=ROOT/'run-paths.json'


def walk(k,a,d):
    reader=Census(k,80)
    child=a+(1<<d)
    here=child
    path=[]
    for h in range(d+1,d+5):
        need(reader.degree(here,h)[2]==3,'lost parent')
        nodes=[]
        for x in [here,here+(1<<h)]:
            _,m,L=reader.degree(x,h+1)
            fac=product.factors(x,h+1,m)
            price=sum(h+1-s for _,s in fac)+m-h-1
            q=product.normalized(k,fac,m)
            deg=max(i for i,z in enumerate(q) if z)
            need(m<x and m<=k and deg+1==L and price+1<=4*(h+1),'wrong cell')
            nodes.append([m,price,deg])
        path.append([here,h,nodes])
        l,r=(deg+1 for _,_,deg in nodes)
        if (l,r)==(1,1):return path,2
        if (l,r)==(2,2):return path,0
        need((l,r) in [(3,1),(1,3)],'unknown path')
        if r==3:here+=1<<h
    raise ArithmeticError((k,'unresolved'))


def predict():
    classes=[classify(n,p,b) for n,p in [(4,3),(5,4)] for b in (0,1)]
    trails=[]; predicted=[];exceptions=[];modes=Counter()
    for k in range(2,2049):
        for row in classes:
            if k%(1<<row['width'])!=row['base']:continue
            a=row['address'];d=row['depth']
            if k%(1<<(row['width']+2))!=row['transfer']:
                predicted.append([k,a,d,2]);modes[f'{a} direct']+=1
                continue
            trail,loss=walk(k,a,d)
            trails.append([k,a,loss,trail])
            modes[f'{a} transferred then '+('lost' if loss else 'separated')]+=1
            if loss:
                predicted.append([k,*trail[-1][:2],loss])
            else:
                exceptions.append(k)
    need(len(trails)==33 and len(set(z[0] for z in predicted))==len(predicted),'unexpected size')
    original=[list(map(int,row.split()[:4])) for row in (ROOT/'losses.txt').read_text().splitlines()]
    need(predicted==original,"mismatch in allowance, address, depth or loss")
    ranked={k:u for k,x,d,u in predicted}
    full=[list(map(int,row.split()[:2])) for row in (ROOT/'counts.txt').read_text().splitlines()]
    need(full==[[k,k-ranked.get(k,0)] for k in range(2,2049)],'mismatch in full counts')
    return trails,dict(modes),exceptions


def source(records):
    def note(v):return '⟨'+','.join(map(str,v))+'⟩'
    def line(path):return '['+', '.join('('+note(l)+', '+note(r)+')' for x,d,(l,r) in path)+']'
    expr=[]
    for k,a,loss,path in records:
        if a==10:expr.append('  | '+str(k)+' => '+line(path))
    return """import RunTrail

/- Proposed by run_routes.py. Each child layer, input width and
    direction of travel is verified separately by track_sound. -/
namespace Stripes.Run

def routes : ℕ → List (Note × Note)
"""+"\n".join(expr)+"""
  | _ => []

def endCost (b : ℕ) : ℕ :=
  if b=59 ∨ b=590 ∨ b=955 ∨ b=1083 ∨ b=1979 then 0 else 2

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem all_paths : ∀ i : Fin 16,
    let x := 128*i.val+59
    let y := 128*i.val+78
    track x 138 8 (endCost x) (routes x) ∧ track y 138 8 (endCost y) (routes y) := by
  decide +kernel

end Stripes.Run
"""


if __name__=='__main__':
    records,modes,exc=predict()
    expected=source(records)
    if sys.argv[1:]==['--source']:
        with SOURCE.open('x') as f:f.write(expected)
    else:
        need(SOURCE.read_text()==expected,'proposals changed')
        files=[HERE,SOURCE,HERE.with_name('run_family.py'),Path(local.__file__),Path(product.__file__),
               ROOT/'losses.txt',ROOT/'counts.txt',ROOT/'run-family.json']
        result=dict(scope='Reproduces k=2..2048. The paths certify specific local outcomes, not global completeness.',
            modes=modes,exceptions=exc,columns=['k','from address','lost','path [a,d,children [cut,order,degree]]'],
            records=records,sha256={str(f.relative_to(HERE.parents[2])):sha256(f.read_bytes()).hexdigest() for f in files})
        if sys.argv[1:]==['--record']:
            with OUT.open('x') as f:f.write(json.dumps(result,indent=2)+'\n')
        else:need(sys.argv[1:]==[] and result==json.loads(OUT.read_bytes()),'report mismatch')
    print('Matched all 2047 counts and 127 losses.',modes,exc)
