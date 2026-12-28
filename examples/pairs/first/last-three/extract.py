"""Read the Gen 1 integer tables verbatim and emit Rocq constants.
No mathematical solver is used here. Only literal arrays are accepted.
"""
from pathlib import Path
import ast
import re
import sys

HOME=Path(__file__).resolve().parent
LEAN=HOME/'lean/pinned'
ROCQ=HOME/'rocq/pinned'


def require(ok,why):
    if not ok:raise ValueError(why)


def read(mod,name):
    text=(LEAN/(mod+'.lean')).read_text()
    raw=text.split('def '+name+' :',1)[1].split(':=',1)[1].split('\n\n',1)[0]
    raw=raw.split('\ndef ',1)[0].strip()
    raw=raw.replace('![','[').replace('⟨','(').replace('⟩',')')
    require(re.fullmatch(r'[-0-9, \r\n\t\[\]\(\)]+',raw),(mod,name,raw[-50:]))
    return ast.literal_eval(raw)


def roc(x):
    if type(x)==int:return str(x) if x>=0 else '('+str(x)+')'
    if type(x)==list:
        inner=';\n  ' if x and type(x[0])==list else ';'
        return '['+inner.join(map(roc,x))+']'
    if type(x)==tuple:return '('+','.join(map(roc,x))+')'
    raise TypeError(x)


def definition(name,kind,x):
    return f'Definition {name} : {kind} :=\n  {roc(x)}.\n'


def fmt4or6(k):
    mod='Tables' if k==4 else 'Data6'
    v,e,c,dual=[read(mod,s) for s in ('vtab','etab','ctab','back')]
    size,rows,letters,variable=(6,3,3,4) if k==4 else (9,5,15,8)
    # Fixed columns do not depend on the missing root or the residue of n.
    # Keep one copy per actual seed and make the extraction test every use.
    common=[[None]*k for _ in range(size)]
    last=[]
    for i in range(k):
        turns=[]
        for t in range(letters):
            small=[]
            require(len(dual[i][t])==size,'dual rows')
            for j in range(size):
                require(len(dual[i][t][j])==rows,'dual width')
            for r in range(rows):
                z=r+(r>=i)
                require(all(len(d[i][t][r])==size for d in (v,e,c)),'slots')
                for j in range(size):
                    slot=v[i][t][r][j],e[i][t][r][j],c[i][t][r][j]
                    if j==variable:
                        small.append(slot)
                    else:
                        require(common[j][z] in (slot,None),('moved constant',k,i,t,r,j))
                        common[j][z]=slot
            turns.append(small)
        last.append(turns)
    common[variable]=[]
    return [definition(f'fixedRead{k}','list (list tag)',common),
            definition(f'movingRead{k}','list (list (list tag))',last),
            definition(f'weights{k}','list (list (list (list (Z*Z))))',dual)]


def facts():
    sections=['(* Generated with extract.py from the pinned warning-bit tables. *)',
      'From Stdlib Require Import List ZArith.',
      'Import ListNotations.','Open Scope Z_scope.','Definition tag := (Z*Z*Z)%type.\n']
    for k in (4,6,8):
        seed=read('Roots'+str(k),'seed')
        require(len(seed)==k,'seed count')
        sections.append(definition('seed'+str(k),'list Z',seed))
    sections+=fmt4or6(4)+fmt4or6(6)
    sections += [definition(name+'8','list (list tag)',read('Data8',name))
                 for name in ('fixRead','corrRead','baseRead')]
    sections.append(definition('weights8','list (list (list (Z*Z)))',read('Data8','back')))
    return '\n'.join(sections)


def generators():
    sections=['(* Generated with extract.py from the pinned integer polynomials. *)',
      'From Stdlib Require Import List ZArith.',
      'Import ListNotations.','Open Scope Z_scope.\n']
    for name in ('fixed','partner'):
        sections.append(definition(name+'6','list (list Z)',[list(t) for t in read('Generators6',name)]))
    sections.append(definition('exponent6','list Z',read('Generators6','exponent')))
    patches=read('Generators6','patch')
    require(all(len(t)==11 for t in patches) and len(patches)==15,'patch shape')
    sections.append(definition('patch6','list (list Z * list (list Z))',
        [(list(t[:6]),[list(y) for y in t[6:]]) for t in patches]))
    for name in ('fixed','corr'):
        sections.append(definition(name+'8','list (list Z * list Z * Z)',
            [(list(a),list(b),c) for a,b,c in read('Data8',name)]))
    return '\n'.join(sections)


def verify():
    for name,data in [('Readings53',facts()),('Generators53',generators())]:
        require((ROCQ/(name+'.v')).read_text()==data,name)
        print('PASS',name,'agrees with the pinned constants and all repeated slots.')


if __name__=='__main__':
    if len(sys.argv)==1:verify()
    elif sys.argv[1:] in (['readings'],['generators']):
        sys.stdout.write(facts() if sys.argv[1]=='readings' else generators())
    else:raise ValueError('no arguments, readings or generators')
