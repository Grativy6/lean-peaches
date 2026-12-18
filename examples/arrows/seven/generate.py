"""Generate disposable Lean witnesses. Lean checks each one against its
own ordered list of six-row choices, including the singular matrices."""
import itertools
from math import lcm
from fractions import Fraction
from pathlib import Path
import lower

def null(f):
    r=[[Fraction(a) for a in row] for row in f]
    pivots=[]
    for j in range(6):
        i=len(pivots)
        k=next((t for t in range(i,6) if r[t][j]),None)
        if k is None:continue
        r[i],r[k]=r[k],r[i]
        a=r[i][j]
        r[i]=[x/a for x in r[i]]
        for t in range(6):
            if t==i:continue
            r[t]=[x-r[t][j]*y for x,y in zip(r[t],r[i])]
        pivots.append(j)
    free=next(j for j in range(6) if j not in pivots)
    x=[Fraction(int(j==free)) for j in range(6)]
    for i,j in enumerate(pivots):
        x[j]=-r[i][free]
    d=lcm(*(q.denominator for q in x))
    return tuple(int(q*d) for q in x)


def vstr(v):
    return '⟨'+','.join(map(str,v))+'⟩'


def table(cols):
    return '['+','.join(vstr(c) for c in cols)+']'


def generate(root):
    forms,count,cases=lower.six()
    valid={i:(m,s) for i,m,s,t in cases}
    classes={}
    witnesses=[]
    for i in itertools.combinations(range(12),6):
        if i not in valid:
            w=null([forms[j] for j in i])
            witnesses.append('.singular '+vstr(w))
        else:
            cols,s=valid[i]
            if s not in classes: classes[s]=(len(classes),cols)
            n,canonical=classes[s]
            equiv=lower.congruence(cols,canonical)
            variant=[tuple(x*a for a in canonical[j]) for j,x in equiv]
            witnesses.append(f'.basis {table(cols)} {table(variant)} family{n}')
    assert len(classes)==17 and len(witnesses)==924
    header=['open Six','set_option maxHeartbeats 8000000','set_option maxRecDepth 8192']
    def write(name,imports,lines):
        (root/(name+'.lean')).write_text('\n'.join(['import '+k for k in imports]+header+lines)+'\n')
    letters=[f'def family{i} : List V := {table(m)}' for i,m in classes.values()]
    letters.append('def families : List (List V) := ['+','.join(f'family{i}' for i in range(17))+']')
    write('Frames',['FiniteCheck'],letters)
    modules=[]
    names=['Six.options','Six.total']
    def group(name,propositions):
        items=[]
        for tag,prop in propositions:
            items.append(f'theorem {tag} : {prop} = true := by decide +kernel')
            names.append(tag)
        write(name,['Frames'],items)
        modules.append(name)
    for i in range(17):
        group('Geometry'+str(i),[(f'safe{i}',f'okBasis family{i}')])
    for i in range(1,64,4):
        group('Old'+str(i),[(f'parity{j}',f'okBlock (parity {j})') for j in range(i,min(i+4,64))])
    group('OldZero',[(f'drop{j}',f'okBlock (parityBox 0 (original.eraseIdx {j}))') for j in range(6)])
    for i in range(0,924,42):
        part=witnesses[i:i+42]
        name='Chunk'+str(i)
        lines=[f'def data{i} : List Witness := [\n'+',\n'.join(part)+'\n]',
               f'theorem rows{i} : data{i}.length = 42 ∧ batch {i} families data{i} = true := by decide +kernel']
        write(name,['Frames'],lines)
        names.append('rows'+str(i))
        modules.append(name)
    write('Collected',modules,['#print axioms '+s for s in names])
    return modules,names
