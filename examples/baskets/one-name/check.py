"""A finite cross-check of the frozen seven-module register and Rust reader."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import json
import subprocess
from verify import ROOT,require,digest

frozen=ROOT/'common/census/index.json'
tsv=frozen.with_name('appearances.tsv')
table=json.loads(frozen.read_bytes())
ms=table['modules']
names=table['names']
stamp='1110020'
owners={name:[m['number'] for m in ms if k in m['names']] for k,name in enumerate(names)}


def validate():
    hits=[(kit,m['module'],names[i]) for m in ms for i in m['names'] for kit in m['appearances']]
    raw=[tuple(r.split('\t')) for r in tsv.read_text().splitlines()]
    require(len(raw)==len(set(raw))==256 and sorted(raw)==sorted(hits),'appearance list')
    require(len(set((m,k) for _,m,k in raw))==77 and len(names)==69,'qualification')
    print('PASS 256 appearances, 77 qualified laws, 69 short names. Frozen dictionary',digest(frozen))
    print('Short-name multiplicities',sorted(Counter(map(len,owners.values())).items()))
    print('Membership file',digest(tsv))


def lookup(code,k,label):
    found=[ms[i]['module'] for i in owners.get(k,[]) if code[i]==label]
    if not found:return 'unknown'
    if len(found)>1:return 'ambiguous'
    return found[0]+'.'+k


def queries():
    for code in [stamp,'0000000','0101101','0123456']:
        for name in names+['UnlistedLaw']:
            for digit in '0123456':
                yield 'read '+code+' '+name+' '+digit,lookup(code,name,digit)
    for bad in ['','audit 011','audit 111002r','read 1110020','rename 1110020 DeskLaw 1',
                'read 1110020 DeskLaw 00','audit 1110020 x','read 1110020 DeskLaw 1 extra']:
        yield bad,'invalid'


def audits():
    duplicated=[v for v in owners.values() if len(v)>1]
    for size in range(1,5):
        total=valid=0
        for t in product('0123'[:size],repeat=len(ms)):
            code=''.join(t)
            bad=sum(len({code[i] for i in occ})<len(occ) for occ in duplicated)
            total+=1
            valid+=bad==0
            yield 'audit '+code,'ambiguous-names '+str(bad)
        require(valid==[0,0,144,2592][size-1],'assignment count')
        print('Marks',size,'valid',valid,'out of',total)


def native(cases):
    src=ROOT/'rust/scope.rs'
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(src))
    requests,answers=zip(*cases)
    with TemporaryDirectory() as td:
        exe=Path(td)/'scope'
        for level in [0,3]:
            subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={level}',
                            str(src),'-o',str(exe)],timeout=45,check=True)
            p=subprocess.run([exe],input='\n'.join(requests)+'\n',text=True,
                             capture_output=True,timeout=45,check=True)
            require(not p.stderr and tuple(p.stdout.splitlines())==answers,'Rust mismatch')
            print('PASS Rust opt-level',level,len(answers),'requests')


if __name__=='__main__':
    validate()
    require(lookup(stamp,'DeskLaw','2')=='Palette.DeskLaw','scope')
    require(lookup('0000000','DeskLaw','0')=='ambiguous','failed ambiguity control')
    require(lookup(stamp,'DeskLaw','3')=='unknown','failed unknown control')
    native([*audits(),*queries()])
    print('CONTROL a late module with the same mark and name cannot be detected in the old snapshot.')
    print('The reader only has the frozen catalog and accepts Palette.DeskLaw for DeskLaw with mark 2.')
