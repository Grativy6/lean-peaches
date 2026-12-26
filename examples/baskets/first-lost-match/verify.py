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
LEAN = ROOT / 'lean/FirstReview.lean'
ROCQ = ROOT / 'rocq/FirstReview.v'
PINS = {'TwoReadings':'84e5ba93c78301e44e8d2221fc2949920d8da2375e0db2437b73e9419d6af32d',
        'RunNames':'2aeaa77897aa11253b45479a15c710ae7315557c55d41d07004353a3393c7aea',
        'LineItems':'0a109b74bb7ca217ab6baba10a50149028c321ee3d703f303484fa6876f22b40',
        'Shortest':'71aeb041c3eaa8b99c01680c173f82c4c5219f9abf7a847a35f844fae59c737f',
        'Withheld':'be68328b15952670e8011faf4e3ae2a26c9add7814fc2ae93c0dcf5a6526cc31',
        'Redactions':'00dbbaf0df7b77b0085fc9451d172dd3a50cddf8d96efee33e6bd77aeeaff0e6',
        'KeepQuotes':'e2a827c2922e1d49659daf01493cde772ef8303fc0c66c7f421e3ad9b4461b08'}
OLD=ROOT/'rocq/pinned/RunNames.v'
OLDER='8a985693ad71d136aec812e5320998d0c99aa0b88122e7f1f2e95c231d05cbb2'
EXTRA = {
    'LineItems':('929f4654c1d2df134a799dcca7acfd46de45fc8b8c713a2572e5d6f81227776c',28,13),
    'Shortest':('7c50f135c011c655cb4f8b1424b911b1a856db4777ba1c061348e5eb1a424811',26,13),
    'Withheld':('19108bd407378d47c25075f62dd27bbe2da25a18b7f30ab9e3e00d41d9f07008',25,14),
    'Redactions':('0ec62c09b09bec7e97faf8b868933a55c4b6a967bb5ee8448690972e0678be6a',24,13),
    'KeepQuotes':('cd6c68942eba7fe5c619544382fd04e94b15db89fd9a009ac09674422238abc7',23,12),
}
MUTATIONS = [
    ("Include lines the original would already fail", "(andB (notB (d i x)) (d (f j) x))", "(andB (d i x) (d (f j) x))"),
    ("Forget the group test in the new column", "(notB (sameN (g i) (g (f j))))", "(sameN (g i) (g (f j)))"),
    ("Understate the number of checks needed", "(leN k (least r (successor t)))", "(leN k (least r t))"),
    ("Put the first loss inside the protected allowance", "(Earliest t h (successor r) (Demo q) (Tags q r) r Prefix (successor q))", "(Earliest t h (successor r) (Demo q) (Tags q r) r Prefix q)"),
    ("Blame a nonempty copy on a zero-slot test", "(both (ltN zero m) (eqN r zero))", "(both (ltN zero m) (ltN zero r))"),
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
    terms(LEAN,ROCQ,23,11)
    pins=(ROOT/'common/Vocabulary.txt').read_bytes()
    for src,token,next_token,first in [(LEAN,b'[Lean]\n',b'[Rocq]\n',b'def Delta :'),
                                       (ROCQ,b'[Rocq]\n',None,b'Definition Delta :')]:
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
    proof='private theorem front ' if lean else 'Lemma in_front '
    first=code[:code.index(proof)].count('\n')+1
    args=['lean','-j2',file.name] if lean else ['rocq','c','-q',file.name]
    for what,a,b in MUTATIONS:
        require(code.count(a)==1, ('mutation target',what,code.count(a)))
        file.write_bytes(code.replace(a,b).encode())
        msg=run(d,*args,error=True)
        require(not re.search(r'syntax error|unexpected token|unexpected identifier|unknown identifier|unknown constant|parser error',msg,re.I),('not a proof failure',what,msg[:320]))
        loc=re.search(r'FirstReview\.lean:(\d+):\d+: error' if lean else
                      r'FirstReview\.v", line (\d+),',msg)
        require(loc and int(loc[1])>=first, ('expected proof failure',what,msg[:500]))
        print('REJECT',src.name,what,'in proof at line',loc[1])


def check_lean(d,dual,mutate):
    shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
    version=run(d,'lean','--version').strip()
    require('4.37.0-rc1' in version,version)
    print(version)
    files=[ROOT/'lean/pinned'/f'{k}.lean' for k in PINS]+[LEAN]
    names=[]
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
    require(len(names)==len(set(names))==115,'Lean result inventory')
    (d/'Audit.lean').write_text('import FirstReview\n'+''.join('#print axioms '+n+'\n' for n in names))
    lines=run(d,'lean','-DwarningAsError=true','-o','Audit.olean','Audit.lean').splitlines()
    require(len(lines)==len(names),'Lean axiom report')
    for n,line in zip(names,lines):
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
        require(m and m[1]==n and (not m[2] or set(m[2].split(', ')) <=
                {'propext','Quot.sound','Classical.choice'}),line)
        if n.startswith('FirstReview.'):
            print(line)
    print('PASS 11 new Lean theorems and 104 pinned results.')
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
    require(len(names)==len(set(names))==18,'Rocq inventory')
    a='Require FirstReview.\n'+''.join('Print Assumptions FirstReview.'+k+'.\n' for k in names)
    (d/'Audit.v').write_text(a)
    msg=run(d,'rocq','c','-q','Audit.v')
    require(msg.count('Closed under the global context')==len(names) and 'Axioms:' not in msg,'Rocq assumptions')
    print('PASS all 18 new Rocq proofs closed under the global context.')
    print(' '.join(names))
    run(d,'rocqchk','-silent','FirstReview')
    print('PASS rocqchk including dependencies.')
    if mutate:
        perturb(d,ROCQ,False)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--only',choices=['lean','rocq','contract'])
    parser.add_argument('--dual',action='store_true',help='Also replay the Lean export in two readers')
    parser.add_argument('--mutate',action='store_true',help='Challenge the proofs with 5 altered definitions')
    args=parser.parse_args()
    common()
    if args.only in (None,'lean'):
        with TemporaryDirectory() as td:
            check_lean(Path(td),args.dual,args.mutate)
    if args.only in (None,'rocq'):
        with TemporaryDirectory() as td:
            check_rocq(Path(td),args.mutate)
