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
LEAN = ROOT / 'lean/MatchRows.lean'
ROCQ = ROOT / 'rocq/MatchRows.v'
PINS = {'TwoReadings':'84e5ba93c78301e44e8d2221fc2949920d8da2375e0db2437b73e9419d6af32d',
        'RunNames':'2aeaa77897aa11253b45479a15c710ae7315557c55d41d07004353a3393c7aea',
        'LineItems':'0a109b74bb7ca217ab6baba10a50149028c321ee3d703f303484fa6876f22b40',
        'EveryQuote':'5f88191d8adbe45277028519ae2c259447cd300d46c5d925887f448db9bf95ec',
        'DecisionTime':'130117c0c6764b22f41b63caedfe96cf80c90671380947bc31a5c15c2f112e68',
        'AllPairs':'9d979adc9187c6da47c3e1e8aa67ca07670f30d4b82d27198eb2b8f9c40f2296',
        'BeforeGroups':'389a0b2e1ff7354066bc03705fdb120d95ccf19beb0a8c8ccbf67cc4bc5ff217',
        'OmissionClock':'2ed9e53aa3f63df443f48e54db1be04c1aa2f910c319c1d499abcdda8bf3409f',
        'RuleBook':'32e57a941759014756e26717e9d758fb6d98dbb57a03672a13d50ef23838fe02',
        'SameScore':'98ebbef65db881aabe569f5703eaa91c5e0d776cf648e050a4301ea49d3beb50',
        'Overcount':'99b7f48f8790ff7cc130f477ec6c0667ccbbaf1159bc3c45c958eab7ec38746b',
        'EditPrice':'7cc93e6bf910bed42706e54a5d287aa0ee5207087784ccc2ec9af24d0f6f8020',
        'BatchChange':'94309240b07e81fe9fc9a63a4f64677eadf16e89fb710601a800ab6478aedc19'}
OLD=ROOT/'rocq/pinned/RunNames.v'
OLDER='8a985693ad71d136aec812e5320998d0c99aa0b88122e7f1f2e95c231d05cbb2'
EXTRA = {
    'LineItems':('929f4654c1d2df134a799dcca7acfd46de45fc8b8c713a2572e5d6f81227776c',28,13),
    'EveryQuote':('072db608a076a839c21428720198e3e0a82597d20c35dca443a79ce01a3f3e01',28,16),
    'DecisionTime':('7ee57f420891f7eec03b8e6acb60983c8e577176249b056ee983b61a60b7fbf4',37,16),
    'AllPairs':('eab04430b5f24a36e1ddac49534afc8f5974ca63aba5a0787ff5b8d9c5c62c65',29,15),
    'BeforeGroups':('2f6fd426b60e13ba0cd9059327ad762167b62b6e3b2ec25d94c263b37672d46b',31,15),
    'OmissionClock':('928d40f3efccb1e6ed804ac474cb1cbaff6181d8553c365ef707b631be14b4b8',35,15),
    'RuleBook':('f54ad3e521f73194ab82dec45a3f79452d2f9a5ef960e433329bc6f0a9b09390',38,18),
    'SameScore':('3c253db04df74f3046175659d29ed3cdb2572b332c61b5826cb8490cf9d7281e',50,20),
    'Overcount':('92b3857ce3d469bddf4d6c0b5467a7000d12f367c1819526ce3a3ac2eb68060d',37,20),
    'EditPrice':('c1922f71f0f92d9713102a5ebbe5fc702bfb9049993a4d5f47b0292d669911a9',39,21),
    'BatchChange':('6b66072e26f9620b364f574c61ffe71c30409cb567a11b155ab039db8ab24f02',49,21),
}
MUTATIONS = [
    ("Call names in the line gaps", "(eqB (d i x) off)", "(eqB (d i x) lit)"),
    ("Require the two omissions to come from the same line", "both (neN i j)\n    (both (Hole k d i x)", "both (eqN i j)\n    (both (Hole k d i x)"),
    ("Project by union rather than intersection", "fun k d s x => andB (Venue k d x) (s x)", "fun k d s x => orB (Venue k d x) (s x)"),
    ("Count pairs with replacement", "fun k => sumN k (fun i => i)", "fun k => sumN k (fun i => successor i)"),
    ("Allow one fewer row", "implies (CoversAll n m h k d) (leN (PairCount k) n)", "implies (CoversAll n m h k d) (leN (PairCount k) (minus n one))"),
    ("Print only the first member of each pair", "fun w r z => PairMask (w z) (r z)", "fun w r z => PairMask (w z) (addN (w z) (minus (r z) (r z)))"),
    ("Accept 135 raw rows for seventeen lines", "(leN (times seventeen (times two four)) n)", "(leN (minus (times seventeen (times two four)) one) n)"),
    ("Treat required examples as sufficient in the presence of conflicting rows", "(NoStrays n m h k (Selected b w))", "(CoversAll n m h k (Selected b w))"),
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
    terms(LEAN,ROCQ,53,24)
    pins=(ROOT/'common/Vocabulary.txt').read_bytes()
    for src,token,next_token,first in [(LEAN,b'[Lean]\n',b'[Rocq]\n',b'def Venue :'),
                                       (ROCQ,b'[Rocq]\n',None,b'Definition Venue :')]:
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
    proof='private theorem any_ok ' if lean else 'Theorem venue_law '
    first=code[:code.index(proof)].count('\n')+1
    args=['lean','-j2',file.name] if lean else ['rocq','c','-q',file.name]
    for what,a,b in MUTATIONS:
        require(code.count(a)==1, ('mutation target',what,code.count(a)))
        file.write_bytes(code.replace(a,b).encode())
        msg=run(d,*args,error=True)
        require(not re.search(r'syntax error|unexpected token|unexpected identifier|unknown identifier|unknown constant|parser error',msg,re.I),('not a proof failure',what,msg[:320]))
        loc=re.search(r'MatchRows\.lean:(\d+):\d+: error' if lean else
                      r'MatchRows\.v", line (\d+),',msg)
        require(loc and int(loc[1])>=first, ('expected proof failure',what,msg[:500]))
        print('REJECT',src.name,what,'in proof at line',loc[1])


def check_lean(d,dual,mutate):
    shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
    version=run(d,'lean','--version').strip()
    require('4.37.0-rc1' in version,version)
    print(version)
    files=[ROOT/'lean/pinned'/f'{k}.lean' for k in PINS]+[LEAN]
    names=[]
    require(len(re.findall(r'(?m)^private theorem \w+',LEAN.read_text(encoding='utf8')))==22,'helper count')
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
    require(len(names)==len(set(names))==253,'Lean result inventory')
    (d/'Audit.lean').write_text('import MatchRows\n'+''.join('#print axioms '+n+'\n' for n in names))
    lines=run(d,'lean','-DwarningAsError=true','-o','Audit.olean','Audit.lean').splitlines()
    require(len(lines)==len(names),'Lean axiom report')
    for n,line in zip(names,lines):
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
        require(m and m[1]==n and (not m[2] or set(m[2].split(', ')) <=
                {'propext','Quot.sound','Classical.choice'}),line)
        if n.startswith('MatchRows.'):
            print(line)
    print('PASS 24 new Lean theorems and 229 pinned results.')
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
    require(len(names)==len(set(names))==44,'Rocq inventory')
    a='Require MatchRows.\n'+''.join('Print Assumptions MatchRows.'+k+'.\n' for k in names)
    (d/'Audit.v').write_text(a)
    msg=run(d,'rocq','c','-q','Audit.v')
    require(msg.count('Closed under the global context')==len(names) and 'Axioms:' not in msg,'Rocq assumptions')
    print('PASS all 44 new Rocq proofs closed under the global context.')
    print(' '.join(names))
    run(d,'rocqchk','-silent','MatchRows')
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
