"""Build a witness, not a lower bound. The proof checks every permitted pair of plans."""
from pathlib import Path
import sys,json
path=Path(__file__).resolve().parent
desk=path.parent
sys.path.insert(0,str(desk/'comparisons'))
from names import need,get,graph,first,crosswalk
from schedule import assign

def constraints(names):
    floor={i:max(sum(v<=i for v in group)for group in names.values()) for i in range(7,102)}
    return {i:floor[max(i,7)] for i in range(1,102)}

def joint(n):
    # Tie all undisturbed modules. Make two copies of each of B08 and B34.
    # A uses 3/2. B uses 2/12. No copy may conflict with a common neighbor.
    g=graph(n);caps=constraints(n)
    caps.update({8:4,34:13,102:3,103:13})
    fixed={**first,8:3,34:2,102:2,103:12}
    for old,new in [(8,102),(34,103)]:
        g[new]=g[old]-{8,34,102,103}
        for j in g[new]:g[j].add(new)
    g[102].add(103);g[103].add(102)
    found,_=assign(g,caps,fixed,103)
    need(found is not None,'no joint construction')
    a=[0]+[found[i] for i in range(1,102)]
    b=a.copy();b[8]=found[102];b[34]=found[103]
    return a,b

def construct():
    n=get();g=graph(n)
    a,b=joint(n)
    witnesses={8:b,34:a}
    caps=constraints(n);caps[8]+=1
    for i in (24,26,28,33,45):
        found,_=assign(g,caps,{**first,i:2},101)
        need(found is not None,i)
        witnesses[i]=[0]+[found[u]for u in range(1,102)]
    for target,row in witnesses.items():
        need([t for t in n['PriceLaw'] if row[t]==2]==[target],target)
    return dict(byOwner=dict(sorted(witnesses.items())),holders=n['PriceLaw'])

def literal(d,rocq):
    p=['From Stdlib Require Import List.','Import ListNotations.'] if rocq else []
    for key,v in [('priced',d['holders']),*[(f'plan{i}',v) for i,v in d['byOwner'].items()]]:
        if rocq:p.append(f'Definition {key} : list nat := '+str(v).replace(', ',';')+'.')
        else:p.append(f'def {key} : List Nat := '+str(v).replace(' ',''))
    return '\n'.join(p)+'\n'

def bind(f,content,create=False):
    if create and not f.exists():
        with f.open('x',encoding='utf8',newline='\n')as h:h.write(content)
    need(f.read_text(encoding='utf8')==content,f)
def main():
    d=construct()
    create='--seed' in sys.argv
    bind(path/'books.json',json.dumps(d,indent=1)+'\n',create)
    for lang in ('lean','v'):
        bind(path/('BookData.'+lang),literal(d,lang=='v'),create)
    print('PriceLaw owners',*d['holders'])
    print('Seven witnessed readings of mark 2',*d['byOwner'])
    print('Joint assignment differences',[i for i in range(1,102) if d['byOwner'][8][i]!=d['byOwner'][34][i]])
if __name__=='__main__':main()
