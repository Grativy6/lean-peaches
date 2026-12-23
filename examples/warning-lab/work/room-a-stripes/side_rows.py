"""Propose the small polynomial certificates outside the two leading
stripes. Only --source creates the new Lean file, with exclusive create.
The proof of the resulting lower bound does not assume the old table.
"""
import sys,json
from pathlib import Path
from collections import Counter
from hashlib import sha256
import local,parity_check

HERE=Path(__file__).resolve().parent
R=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
FREQ=R/'frequency-verified/frequency.json'
FAMILY=R/'run-family.json'
OUT=R/'side-rows.json'
SOURCE=HERE/'SideRows.lean'
WIDTH=83


def require(test,why):
    if not test:raise ArithmeticError(why)


def certificate(x,e,a,d):
    # Use one common cutoff for all three products. A new pole in
    # the last stage raises only the common content, not the index.
    c=local.Census(x,220)
    stages=[(a,d),(a,d+1),(a+(1<<d),d+1)]
    prices=[c.degree(z,h)[1] for z,h in stages]
    m=max(prices)
    orders=[]
    words=[]
    for (z,h),q in zip(stages,prices):
        terms=parity_check.factors(z,h,m)
        v=q+sum(h-t for _,t in terms)-h
        require(v<4*h and m<=x,('capacity',x,z,h,v))
        words.append(max(q+1-s-j+(j.bit_length()-1) for j,(_,s) in enumerate(terms) if j))
        orders.append(v)
    wide=max(e,*words)
    require(e<=wide<=min(e+1,WIDTH),'width')
    tests=[]
    for i in range(1<<(wide-e)):
        y=x+(i<<e)
        for j,((z,h),q) in enumerate(zip(stages,prices)):
            coeff=parity_check.normalized(y,parity_check.factors(z,h,m),q)
            active=[i for i,c in enumerate(coeff) if c]
            require(active in ([[2],[0,2],[0,1,2]] if j==0 else [[0]]),(y,a,d,active))
        tests.append([y,wide,a,d,m,*orders])
    return tests


def prepare():
    previous=json.loads(FREQ.read_bytes())
    require(previous['through']==71,'input changed')
    runs=json.loads(FAMILY.read_bytes())['data']
    grouped=[]
    for x,e,a,d in previous['losses']:
        if any((a-f['address'])%(1<<f['depth'])==0 for f in runs):continue
        if x%32 in [14,27]:
            require((x,e,a,d)==(1082027908414798,52,99,54) and x%512==334,'new overlap')
            continue
        grouped.append((x,e,a,d))
    require(len(grouped)==67,'outside count')
    automatic=[(q['base'],q['width'],q['address'],q['depth'])
               for q in runs if q['address'] in [34,122,130]]
    require(len(automatic)==6,'direct count')
    rows=[]
    for x,e,a,d in sorted(grouped+automatic,key=lambda z:(z[3],z[2],z[0])):
        rows.extend(certificate(x,e,a,d))
    require(sum(1<<(WIDTH-e) for x,e,*_ in rows)==
            sum(1<<(WIDTH-e) for x,e,*_ in grouped+automatic),'extension mass')
    for i,(x,e,*_) in enumerate(rows):
        require(5<=e<=WIDTH and x<1<<e and x%32 not in [14,27],'shape')
        require(all((x-y)%(1<<min(e,f)) for y,f,*_ in rows[:i]),'duplicate')
        require(all((x-q['base'])%(1<<min(e,q['width'])) for q in runs if q['address'] in
                    [18,26,50,58,66,98,114]),'run overlap')
    return rows


def generate(rows):
    parts=["""import StripeTable

/- Integer products proposed by side_rows.py. The kernel checks
   every row, including the precision for all higher input bits. -/
namespace Stripes.Share

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
"""]
    groups=[]
    for i in range(0,len(rows),5):
        name='batch'+str(i//5+1)
        groups.append(name)
        lines=',\n  '.join('⟨'+','.join(map(str,row))+'⟩' for row in rows[i:i+5])
        parts.append(f'''def {name} : List Stripes.Row := [
  {lines}]

theorem {name}_valid : {name}.all Stripes.Row.valid := by decide +kernel
''')
    parts.append('def cells : List Stripes.Row :=\n  '+' ++ '.join(groups)+'\n')
    parts.append('theorem cells_valid : cells.all Stripes.Row.valid := by\n  simp only [cells,List.all_append,\n    '+
                 ', '.join(name+'_valid' for name in groups)+',Bool.and_self]\n')
    return '\n'.join(parts)+'\nend Stripes.Share\n'


if __name__=='__main__':
    rows=prepare()
    text=generate(rows)
    if sys.argv[1:]==['--source']:
        with SOURCE.open('x') as f:f.write(text)
    else:
        require(SOURCE.read_text()==text,'proposal changed')
        files=[FREQ,FAMILY,Path(__file__),Path(local.__file__),Path(parity_check.__file__),
               Path(parity_check.parity.__file__),SOURCE]
        report=dict(scope='67 non-overlapping earlier classes and six direct words at addresses 34, 122 and 130.',
            count=len(rows),cover=sum(1<<(WIDTH-e) for _,e,*_ in rows),
            rows=rows,sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest() for f in files})
        require(json.loads(json.dumps(report))==report,'format')
        if sys.argv[1:]==['--record']:
            with OUT.open('x') as f:f.write(json.dumps(report,indent=2)+'\n')
        else:require(sys.argv[1:]==[] and json.loads(OUT.read_bytes())==report,'arithmetic changed')
    print('Rows',len(rows),'word lengths',sorted(Counter(z[1] for z in rows).items()))
