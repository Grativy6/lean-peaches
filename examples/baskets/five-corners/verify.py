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
LEAN = ROOT / 'lean/FiveCorners.lean'
ROCQ = ROOT / 'rocq/FiveCorners.v'
PINS = {
    'SunflowerGaps':'f6815711542bcc37e127055a1495ec8a0d48f036380b955f2f369e3125487f78',
    'OneBend':'69131b1d9128b20a41e77c8667fdf914de3b85dbaa4f1d2bfe80a15fd741045a',
    'BentTrial':'df8b60931d953890d277c7212451ced0c36e388381300b4308b1263c7ecf90f9',
    'GentleTurn':'2fb9e8156896aaaaa1c5ebdff9f39032a997abbdb1901a270c0d58e4a9e3f244',
    'Clearance':'159d3bb9c535381ee8154fdd62a600ba36b1dfbac1d86518340001e8d22f00f4',
    'ThreeCorners':'26be8e6591cfbabe21213b4ce2adffebbb3df25361108ff258254ac5ba7cf9e2'}
RPINS = {
    'SunflowerGaps':'3f674d9ccea206f794067c856771413b9cb3ec4caba978bcd0f815fa8c5f6a0d',
    'OneBend':'00296b65868861c5199c04d0154a4869375572f1654829873bb82ff1738d9c10',
    'BentTrial':'4c188ceb5e82d5b5713f8a31f88aa5270927a4cecb7e246d44a07ac2a36ca5b2',
    'GentleTurn':'e62b9ac26edc625f81b9b15d75b676effb03a76cbcb9ee2a4e97e7715e39b356',
    'Clearance':'71b5b84f3767c00e3acfe134e692bedd99192a0cbda3172b4b03561bed25e819',
    'ThreeCorners':'f9673a9bf17b03653cde411044efbbabe611da1b24feae80163388172e2b01d2'}
MUTATIONS = [
  [
    "Erase an irrelevant gap instead of row 56",
    "(Erase startB)",
    "(Erase west)"
  ],
  [
    "Slide the corner one numerator unit",
    "19654640876474206",
    "19654640876474207"
  ],
  [
    "Demand one unit of extra narrowing",
    "14976456637206",
    "14976456637205"
  ],
  [
    "Move the second endpoint",
    "5565669427722339",
    "5565669427722338"
  ],
  [
    "Increase the optimal opening numerator",
    "419471661",
    "419471662"
  ],
  [
    "Decrease the optimal opening numerator",
    "419471661",
    "419471660"
  ],
  [
    "Keep the previous full-clearance example as optimal",
    "Optimal pivot5 endQ endB",
    "Optimal winnerJoint winnerTipA winnerTipB"
  ],
  [
    "Reverse the zero-clearance comparison",
    "(ltZ (mulZ rho top) (mulZ kappa bottom))",
    "(ltZ (mulZ kappa bottom) (mulZ rho top))"
  ]
]

def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(d, *args, stream=subprocess.PIPE, error=False):
    r = subprocess.run(args, cwd=d, env=dict(os.environ, LEAN_PATH=str(d)), timeout=390,
                       stdout=stream, stderr=subprocess.PIPE)
    msg = ((r.stdout or b'')+r.stderr).decode('utf8', errors='replace')
    if error:
        require(r.returncode != 0 and re.search(r'\berror[:( ]', msg, re.I), (args, msg[-1000:]))
        return msg
    require(not r.returncode and not re.search(r'warning[: ]|admitted|sorryAx',msg,re.I),
            (args, msg[-2200:]))
    return msg


def common():
    for k in PINS:
        l=ROOT/'lean/pinned'/(k+'.lean')
        r=ROOT/'rocq/pinned'/(k+'.v')
        require(digest(l)==PINS[k] and digest(r)==RPINS[k],k)
        if k=='SunflowerGaps':terms(l,r,44,19)
        if k=='OneBend':terms(l,r,42,17)
        if k=='GentleTurn':terms(l,r,25,7)
        if k=='Clearance':terms(l,r,29,12)
    terms(LEAN,ROCQ,31,13)
    pins=(ROOT/'common/Vocabulary.txt').read_bytes()
    for src,token,next_token,first in [(LEAN,b'[Lean]\n',b'[Rocq]\n',b'def CoreHit :'),
                                       (ROCQ,b'[Rocq]\n',None,b'Definition CoreHit :')]:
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
    proof='theorem exact_width_law ' if lean else 'Theorem exact_width_law '
    first=code[:code.index(proof)].count('\n')+1
    args=['lean','-j2',file.name] if lean else ['rocq','c','-q',file.name]
    # Check the complete fresh file above. In a negative control, stop the
    # deliberately broken source after the first proof expected to reject it.
    # Later errors can obscure the location or consume the diagnostic budget.
    rejectors=["screen_law","contact_law","contact_law","contact_law","ratio_law","ratio_law","ratio_law","refund_law"]
    # These four closed checks need definitions only. First verify the intact
    # isolated proof so missing dependencies cannot count as rejections.
    full=code
    done=set()
    for (what,a,b),target in zip(MUTATIONS,rejectors,strict=True):
        code=full
        anchor=('\ntheorem ' if lean else '\nTheorem ')+target+' :'
        code=full[:full.index(proof)] + full[full.index(anchor)+1:]
        require(code[:code.index(anchor)].count(a)==1,('mutation target',what))
        pos=code.index(anchor)+1
        begin=code[:pos].count('\n')+1
        if lean:
            stop=code.index('\n\n',pos)
            suffix='\n\nend FiveCorners\n'
        else:
            stop=code.index('Qed.',pos)+4
            suffix='\n'
        require(begin>=first and code.index(a)<pos,('scope',target))
        end=code[:stop].count('\n')+1
        if target not in done:
            file.write_bytes((code[:stop]+suffix).encode())
            run(d,*args)
            done.add(target)
        file.write_bytes((code[:stop].replace(a,b,1)+suffix).encode())
        msg=run(d,*args,error=True)
        require(not re.search(r'syntax error|unexpected token|unexpected identifier|unknown identifier|unknown constant|parser error|heartbeat|timed out|timeout',msg,re.I),('not a proof failure',what,msg[:320]))
        loc=re.search(r'FiveCorners\.lean:(\d+):\d+: error' if lean else
                      r'FiveCorners\.v", line (\d+),',msg)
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
    require(len(re.findall(r'(?m)^private theorem \w+',LEAN.read_text(encoding='utf8')))==25,'helper count')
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
    require(len(names)==len(set(names))==104,'Lean result inventory')
    (d/'Audit.lean').write_text('import FiveCorners\n'+''.join('#print axioms '+n+'\n' for n in names))
    lines=run(d,'lean','-DwarningAsError=true','-o','Audit.olean','Audit.lean').splitlines()
    require(len(lines)==len(names),'Lean axiom report')
    for n,line in zip(names,lines):
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
        require(m and m[1]==n and (not m[2] or set(m[2].split(', ')) <=
                {'propext','Quot.sound','Classical.choice'}),line)
        if n.startswith('FiveCorners.'):
            print(line)
    print('PASS 13 named Lean theorems plus 91 from the pinned modules.')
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
    for name in RPINS:
        src=ROOT/'rocq/pinned'/(name+'.v')
        shutil.copyfile(src,d/src.name)
        run(d,'rocq','c','-q',src.name)
    code=ROCQ.read_text(encoding='utf8')
    require(not re.search(r'\b(Axioms?|Admit|Admitted|admit|Parameters?|Unsafe|Abort|native_compute)\b',code),ROCQ)
    shutil.copyfile(ROCQ,d/ROCQ.name)
    run(d,'rocq','c','-q',ROCQ.name)
    names=re.findall(r'(?m)^(?:Lemma|Theorem) (\w+)',code)
    require(len(names)==len(set(names))==26,'Rocq inventory')
    a='Require FiveCorners.\n'+''.join('Print Assumptions FiveCorners.'+k+'.\n' for k in names)
    (d/'Audit.v').write_text(a)
    msg=run(d,'rocq','c','-q','Audit.v')
    require(msg.count('Closed under the global context')==len(names) and 'Axioms:' not in msg,'Rocq assumptions')
    print('PASS all 26 new Rocq proofs closed under the global context.')
    print(' '.join(names))
    run(d,'rocqchk','-silent','FiveCorners')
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
