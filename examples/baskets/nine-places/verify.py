"""Replay the PEAR with Python 3.11 or newer. All proof sources are local."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / 'lean/NinePlaces.lean'
ROCQ = ROOT / 'rocq/NinePlaces.v'
PINS = {'TwoReadings':'84e5ba93c78301e44e8d2221fc2949920d8da2375e0db2437b73e9419d6af32d',
        'RunNames':'2aeaa77897aa11253b45479a15c710ae7315557c55d41d07004353a3393c7aea',
        'LineItems':'0a109b74bb7ca217ab6baba10a50149028c321ee3d703f303484fa6876f22b40',
        'BlindTables':'24c92b3d15ccadab06dfbba05ec6ac358ab8efaa5238951f82cfc9a0bd83e305',
        'SecondPeak':'a7106d13bf2bc737ff63b1e86c0ce8475929faee8821a9f9bd82a44040fedd53',
        'OneMoreBit':'82ee719dbd6c51e208a5b77cf9c35862ac3711b0998c520f1f4241380d2b2ed4',
        'CallSheet':'93fd962236a56bd04015ee11ae258e8e4dd7b0ab499afb4c6b4249aa2c13620e',
        'TwoAtTheTill':'1d91bc52ce1e49204391d33dedd9af5bfe8e0f16becbe7e0e7d041951e314fb5',
        'FiveFaces':'c403ed94b896e8d5ce6835214d322c9dc31fb7c533939138061ad77d869bb81f',
        'BeforeTheTrip':'ee5e4df900311bbacbc47dd1962f16ef8899451eea7f678dc7478ef78f627cb5',
        'TheCallback':'f32f2604aff736d004e6560b572b0b4e361c9cb1d2655a8bc1628d6c4f3bc8e3',
        'QuietCall':'8e3a3d1e4bb007ce55277eef463b03cf08a4310d06beacadab4257663cd8cf05',
        'FragilePositions':'d49d09f292c4b6d5fb37435dae87936344b985e7968002b02da133bed693f74f',
        'ThirtyEight':'5bc0babadd8e3cd926c92eb63672948930beba319f7195bb5cba695ba8683c1f',
}
OLD=ROOT/'rocq/pinned/RunNames.v'
OLDER='8a985693ad71d136aec812e5320998d0c99aa0b88122e7f1f2e95c231d05cbb2'
EXTRA = {
    'LineItems':('929f4654c1d2df134a799dcca7acfd46de45fc8b8c713a2572e5d6f81227776c',28,13),
    'BlindTables':('98cb7464c7337b62df2b0573b70b49eb2ea9506d1697afda028d4eb1dab0384e',49,25),
    'SecondPeak':('f4e60c03c8f596fce725c6d65a6d20b7ec11f3c35cadc6d9d46cf71bfc95c472',59,29),
    'OneMoreBit':('c7a80c43f1216cb48bc4e9723633c32495a02daa9843b3dc1a0f43a0c86efc0f',65,28),
    'CallSheet':('9e660b31c104a59cb82b224810e0de6f2926801a9ae707708b36101aa437fec0',62,32),
    'TwoAtTheTill':('760653a3a632079368611fe7772a7e41bd43f17320eeb0307f8a92e7f7e13847',49,22),
    'FiveFaces':('d9bf7d86c8de185829df4a042db8cc8574cbe7120a3d4dfa055791e663ece0c8',80,30),
    'BeforeTheTrip':('fa51253e5e98efa6c99550635c273ccc2408c0b0145eb58cc10f396b4a119253',66,35),
    'TheCallback':('27a04d38626964a125a48f98e62a99dd5dfa75ece935cf830b921404fd93e4b3',62,24),
    'QuietCall':('8997617d8e2acf5faf4d9e338cbbd7e1c91e6c5bc6e8f4d67722076ef37816c6',19,6),
    'FragilePositions':('b26ec226a077bab3af26a32d0ef61efcaf8a2acaec8d6398bc8e65fd09f32209',78,31),
    'ThirtyEight':('28bef359d560144e31996c96fa610fd4a2b4d85253df46ebeb7fc0b98b2d65d3',46,19),
}
MUTATIONS = [
    ("Charge 76 only once in the added-copy accounting", "sameN (CountAt LocalCall i zero) two", "sameN (CountAt LocalCall i zero) one"),
    ("Understate the non-endpoint weighted second count", "WeightedUses LocalCall i one) thirteen", "WeightedUses LocalCall i one) twelveN"),
    ("Compare different deliveries", "(Delivered seven e) (Delivered (Opp", "(Delivered zero e) (Delivered (Opp"),
    ("Reduce the endpoint cost outside the four slots", "TailPrice LocalCall i) thirtySix", "TailPrice LocalCall i) thirtyEight"),
    ("Allow an extra silent position", "belowAll four (fun e => sameN (CountAt LocalCall i e)", "belowAll five (fun e => sameN (CountAt LocalCall i e)"),
    ("Spend only one line in the designated slot", "(askTwo two seven) noneR", "(oneLine two) noneR"),
    ("Use the wrong joint histogram", "sameRequest (Totals f i) (onWhich p lateCounts counts)", "sameRequest (Totals f i) (onWhich p lateCounts lateCounts)"),
    ("Misprice the cap-only counterexample", "sameN (WeightedBill f (Extra zero) i) (choose p forty thirtyEight)", "sameN (WeightedBill f (Extra zero) i) (choose p thirtyEight thirtyEight)"),
]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(d, *args, stream=subprocess.PIPE, error=False):
    r = subprocess.run(args, cwd=d, env=dict(os.environ, LEAN_PATH=str(d)), timeout=180,
                       stdout=stream, stderr=subprocess.PIPE)
    msg = ((r.stdout or b'')+r.stderr).decode('utf8', errors='replace')
    if error:
        require(r.returncode != 0 and re.search(r'\berror[:( ]', msg, re.I), (args, msg[-1000:]))
        return msg
    require(not r.returncode and not re.search(r'warning[: ]|admitted|sorryAx',msg,re.I),
            (args, msg[-2200:]))
    return msg


def common():
    require(digest(OLD)==OLDER,'pinned Rocq library')
    terms(ROOT/'lean/pinned/RunNames.lean',OLD,38,24)
    for name,(h,defs,nlaws) in EXTRA.items():
        src=ROOT/'rocq/pinned'/(name+'.v')
        require(digest(src)==h,'pinned '+name)
        terms(ROOT/'lean/pinned'/(name+'.lean'),src,defs,nlaws)
    terms(LEAN,ROCQ,59,27)
    pins=(ROOT/'common/Vocabulary.txt').read_bytes()
    for src,token,next_token,first in [(LEAN,b'[Lean]\n',b'[Rocq]\n',b'def Capped :'),
                                       (ROCQ,b'[Rocq]\n',None,b'Definition Capped :')]:
        expected=pins.split(token)[1]
        if next_token:expected=expected.split(next_token)[0]
        require(src.read_bytes().split(first)[0].rstrip()==expected.rstrip(),
                ('Vocabulary changed since review',src.name))
    print('PASS both vocabulary headers match the review copy. Inspect the primitive meanings separately.')


def terms(lean,rocq,n,l):
    raw=(ROOT/'common'/(lean.stem+'.terms')).read_bytes()
    parts=re.split(rb'(?m)^@@ (\w+)\n', raw)
    bodies=dict(zip(parts[1::2],parts[2::2]))
    require(len(parts)==2*n+1 and len(bodies)==n and not parts[0], 'Malformed shared terms')
    laws={k for k in bodies if k.endswith(b'Law')}
    require(len(laws)==l,'Unexpected law inventory')
    for path,kind,ending in [(lean,b'def',b'\n'),(rocq,b'Definition',b'.\n')]:
        data=path.read_bytes()
        for name,body in bodies.items():
            heads=list(re.finditer(rb'(?m)^'+kind+b' '+name+rb' : [^\n]+ :=\n',data))
            require(len(heads)==1 and data[heads[0].end():].startswith(body+ending),
                    ('Shared body mismatch',path.name,name))
        for law in laws:
            name = re.sub(r'([a-z])([A-Z])',r'\1_\2',law.decode()).lower()
            line=(f'theorem {name} : {law.decode()} := by' if path==lean
                  else f'Theorem {name} : {law.decode()}.')
            require(data.decode().splitlines().count(line)==1,('Missing theorem',path.name,line))
        print('Source',path.name,digest(path))
        # A second check compares the exact declared types of every common term.
        # Check local type names as well as the printed base types and arrows.
        declared={}
        for name in bodies:
            sig=re.search(rb'(?m)^'+kind+b' '+name+rb' : ([^\n]+) :=\n',data)[1].decode()
            if path==rocq:
                sig=sig.replace('nat','Nat').replace('bool','Bool').replace('->','→')
            declared[name]=sig
        if path==lean: canonical=declared
        else: require(canonical==declared,'shared type mismatch')
    print(f'PASS {n} matching definition bodies including {l} law statements.',sha256(raw).hexdigest())
    print(' '.join(sorted(x.decode() for x in laws)))


def perturb(d,src,lean):
    file=d/src.name
    code=src.read_text(encoding='utf8')
    proof='private theorem first_aux ' if lean else 'Lemma first_aux '
    first=code[:code.index(proof)].count('\n')+1
    args=['lean','-j2',file.name] if lean else ['rocq','c','-q',file.name]
    # Check the complete fresh file above. In a negative control, stop the
    # deliberately broken source after the first proof expected to reject it.
    # Later errors can obscure the location or consume the diagnostic budget.
    rejectors=["middle_data_law","middle_data_law","bridge_law","base_law","base_law","short_0","short_0","long_0"]
    if not lean:rejectors=['panels_law' if t.startswith(('short_','long_')) else t for t in rejectors]
    for (what,a,b),target in zip(MUTATIONS,rejectors,strict=True):
        require(code.count(a)==1, ('mutation target',what,code.count(a)))
        anchor=('\ntheorem ' if lean else '\nTheorem ')+target+' :'
        if target.startswith(('short_','long_')):anchor='\nprivate theorem '+target+' :'
        pos=code.index(anchor)+1
        begin=code[:pos].count('\n')+1
        if lean:
            stop=code.index('\n' if target.startswith(('short_','long_')) else '\n\n',pos)
            suffix='\n\nend NinePlaces\n'
        else:
            stop=code.index('Qed.',pos)+4
            suffix='\n'
        require(begin>=first and code.index(a)<pos,('scope',target))
        end=code[:stop].count('\n')+1
        file.write_bytes((code[:stop].replace(a,b)+suffix).encode())
        msg=run(d,*args,error=True)
        require(not re.search(r'syntax error|unexpected token|unexpected identifier|unknown identifier|unknown constant|parser error|heartbeat|timed out|timeout',msg,re.I),('not a proof failure',what,msg[:320]))
        loc=re.search(r'NinePlaces\.lean:(\d+):\d+: error' if lean else
                      r'NinePlaces\.v", line (\d+),',msg)
        require(loc and begin<=int(loc[1])<=end, ('expected proof failure',what,msg[:500]))
        if not lean:
            prefix='\n'.join(code.splitlines()[:int(loc[1])-1])
            row=code.splitlines()[int(loc[1])-1]
            require(row.startswith('Proof.') or prefix.rfind('Proof.')>prefix.rfind('Qed.'),('outside Rocq proof',what,loc[1]))
        print('REJECT',src.name,what,'in proof at line',loc[1])


def check_lean(d,dual,mutate):
    shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
    version=run(d,'lean','--version').strip()
    require('4.37.0-rc1' in version,version)
    print(version)
    files=[ROOT/'lean/pinned'/f'{k}.lean' for k in PINS]+[LEAN]
    names=[]
    require(len(re.findall(r'(?m)^private theorem \w+',LEAN.read_text(encoding='utf8')))==53,'helper count')
    for src in files:
        if src.stem in PINS:
            require(digest(src)==PINS[src.stem],('Pinned module changed',src))
        code=src.read_text(encoding='utf8')
        require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b',code),src)
        items=re.findall(r'(?m)^theorem (\w+)',code)
        names += [src.stem+'.'+k for k in items]
        shutil.copyfile(src,d/src.name)
        run(d,'lean','-j2','-DwarningAsError=true','-o',src.stem+'.olean',src.name)
        print('Lean',src.stem,len(items),digest(src))
    require(len(names)==len(set(names))==360,'Lean result inventory')
    (d/'Audit.lean').write_text('import NinePlaces\n'+''.join('#print axioms '+n+'\n' for n in names))
    lines=run(d,'lean','-DwarningAsError=true','-o','Audit.olean','Audit.lean').splitlines()
    require(len(lines)==len(names),'Lean axiom report')
    for n,line in zip(names,lines):
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
        require(m and m[1]==n and (not m[2] or set(m[2].split(', ')) <=
                {'propext','Quot.sound','Classical.choice'}),line)
        if n.startswith('NinePlaces.'):
            print(line)
    print('PASS 27 new Lean theorems and 333 pinned results.')
    if dual:
        nd=d/'terms.ndjson'
        with nd.open('xb') as out:
            run(d,'leanexport','Audit','--',*names,stream=out)
        h=digest(nd)
        require('Lean default kernel accepts' in run(d,'leanchecker','--from-export',str(nd)),'kernel')
        msg=run(d,'lean4lean','-v','--import',str(nd))
        added={l.split('adding thmDecl ',1)[1].split()[0] for l in msg.splitlines() if 'adding thmDecl ' in l}
        require(set(names)<=added and h==digest(nd),'Lean4Lean coverage')
        print('PASS leanchecker and lean4lean on the same export',h)
    if mutate:
        perturb(d,LEAN,True)


def check_rocq(d,mutate):
    print(run(d,'rocq','--version').strip())
    shutil.copyfile(OLD,d/OLD.name)
    run(d,'rocq','c','-q',OLD.name)
    for prev in EXTRA:
        src=ROOT/'rocq/pinned'/(prev+'.v')
        shutil.copyfile(src,d/src.name)
        run(d,'rocq','c','-q',src.name)
    code=ROCQ.read_text(encoding='utf8')
    require(not re.search(r'\b(Axioms?|Admit|Admitted|admit|Parameters?|Unsafe|Abort|native_compute)\b',code),ROCQ)
    shutil.copyfile(ROCQ,d/ROCQ.name)
    run(d,'rocq','c','-q',ROCQ.name)
    names=re.findall(r'(?m)^(?:Lemma|Theorem) (\w+)',code)
    require(len(names)==len(set(names))==59,'Rocq inventory')
    a='Require NinePlaces.\n'+''.join('Print Assumptions NinePlaces.'+k+'.\n' for k in names)
    (d/'Audit.v').write_text(a)
    msg=run(d,'rocq','c','-q','Audit.v')
    require(msg.count('Closed under the global context')==len(names) and 'Axioms:' not in msg,'Rocq assumptions')
    print('PASS all 59 new Rocq proofs closed under the global context.')
    print(' '.join(names))
    run(d,'rocqchk','-silent','NinePlaces')
    print('PASS rocqchk including dependencies.')
    if mutate:
        perturb(d,ROCQ,False)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--only',choices=['lean','rocq','contract'])
    parser.add_argument('--dual',action='store_true',help='Also replay the Lean export in two readers')
    parser.add_argument('--mutate',action='store_true',help='Challenge the proofs with 8 altered claims or definitions')
    args=parser.parse_args()
    common()
    if args.only in (None,'lean'):
        with TemporaryDirectory() as td:
            check_lean(Path(td),args.dual,args.mutate)
    if args.only in (None,'rocq'):
        with TemporaryDirectory() as td:
            check_rocq(Path(td),args.mutate)
