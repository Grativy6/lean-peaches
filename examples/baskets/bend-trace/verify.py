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
LEAN = ROOT / 'lean/BendTrace.lean'
ROCQ = ROOT / 'rocq/BendTrace.v'
PINS = {
    'SunflowerGaps':'f6815711542bcc37e127055a1495ec8a0d48f036380b955f2f369e3125487f78',
    'OneBend':'69131b1d9128b20a41e77c8667fdf914de3b85dbaa4f1d2bfe80a15fd741045a',
    'BentTrial':'df8b60931d953890d277c7212451ced0c36e388381300b4308b1263c7ecf90f9',
    'GentleTurn':'2fb9e8156896aaaaa1c5ebdff9f39032a997abbdb1901a270c0d58e4a9e3f244',
    'Clearance':'159d3bb9c535381ee8154fdd62a600ba36b1dfbac1d86518340001e8d22f00f4',
    'ThreeCorners':'26be8e6591cfbabe21213b4ce2adffebbb3df25361108ff258254ac5ba7cf9e2',
    'FiveCorners':'414feec7251d1dd42894078fd45f2fc86692df21f20c6cb3f4dacee1aa4a5fab',
    'SevenGate':'66411d031569cb6394b81f454542f507fa53d8ccf6879fc595c2034fcbe0a2bb',
    'PivotBound':'66b9adfae30f25c0df6cd755adea4bfddf8582adc138344ad1f0e504151cc022',
    'MovingJoint':'0a46228439da2a1ab66c44141a78dac971cbce9d2d4804a16e41c79e3910ff4e',
    'TwoMidpoints':'84e37fb23289204c91879a2ab8e3b6cd1e2f672845a8cc93f39dbfefa4e544a7'}
RPINS = {
    'SunflowerGaps':'3f674d9ccea206f794067c856771413b9cb3ec4caba978bcd0f815fa8c5f6a0d',
    'OneBend':'00296b65868861c5199c04d0154a4869375572f1654829873bb82ff1738d9c10',
    'BentTrial':'4c188ceb5e82d5b5713f8a31f88aa5270927a4cecb7e246d44a07ac2a36ca5b2',
    'GentleTurn':'e62b9ac26edc625f81b9b15d75b676effb03a76cbcb9ee2a4e97e7715e39b356',
    'Clearance':'71b5b84f3767c00e3acfe134e692bedd99192a0cbda3172b4b03561bed25e819',
    'ThreeCorners':'f9673a9bf17b03653cde411044efbbabe611da1b24feae80163388172e2b01d2',
    'FiveCorners':'63f7950601914a81b57f6fa179051d510ce3db8a92acca1cbd7f38beecb52083',
    'SevenGate':'96ed1bc91c9d8d36db2a3038ab942be72d7e308c6df4cb6a8e5235de4f16b7a8',
    'PivotBound':'4ee9e025a3852a5a7444c49feab7d31a995fad95fec3f7cec9625eb796eb23ed',
    'MovingJoint':'85455937554ef373067e0caeddf72c0657c0b3815e291905a724308bd1744ca7',
    'TwoMidpoints':'a784c06cc1ef895a91e9afcf53b99d2e48cae845ef9365656136bcb54f326747'}
PARTS = {
    # shared terms, laws, private Lean helpers, closed Rocq statements, first term
    'OptimalJoint':(10,4,8,9,'Best'),
    'Hyperbola':(25,13,3,15,'Sq'),
    'BendTrace':(16,9,2,11,'Chord')}
MUTATIONS = {
  "BendTrace": [
    [
      "Shift the chord normal",
      "74065550719",
      "74065550720",
      "bend_law"
    ],
    [
      "Change the sag coefficient",
      "333987753288",
      "333987753287",
      "bend_law"
    ],
    [
      "Tighten the lower witness to 1/8997",
      "8998",
      "8997",
      "middle_law"
    ],
    [
      "Replace a later point with the exact midpoint",
      "1147470677",
      "1147500000",
      "later_law"
    ],
    [
      "Perturb the three-position determinant",
      "3689228722819248",
      "3689228722819249",
      "determinant_law"
    ]
  ],
  "Hyperbola": [
    [
      "Alter the quadratic coefficient",
      ":= 290",
      ":= 291",
      "elimination_law"
    ],
    [
      "Change the mixed term",
      ":= 1623",
      ":= 1622",
      "elimination_law"
    ],
    [
      "Move the width intercept",
      ":= 687",
      ":= 686",
      "system_law"
    ],
    [
      "Change the hyperbola level",
      "534938164808790960",
      "534938164808790961",
      "normal_law"
    ],
    [
      "Move the gold midpoint",
      "-379",
      "-378",
      "pivot_law"
    ]
  ]
}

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
    require(list(PINS)==list(RPINS),"pin list")
    for k in PINS:
        l=ROOT/'lean/pinned'/(k+'.lean')
        r=ROOT/'rocq/pinned'/(k+'.v')
        require(digest(l)==PINS[k] and digest(r)==RPINS[k],k)
        if k=='SunflowerGaps':terms(l,r,44,19)
        if k=='OneBend':terms(l,r,42,17)
        if k=='GentleTurn':terms(l,r,25,7)
        if k=='Clearance':terms(l,r,29,12)
        if k=='FiveCorners':terms(l,r,31,13)
        if k=='SevenGate':terms(l,r,10,4)
        if k=='PivotBound':terms(l,r,13,4)
        if k=='MovingJoint':terms(l,r,26,6)
        if k=='TwoMidpoints':terms(l,r,25,12)
    for k,(count,laws,helpers,rocqs,first) in PARTS.items():
        left=ROOT/'lean'/(k+'.lean')
        right=ROOT/'rocq'/(k+'.v')
        terms(left,right,count,laws)
        pins=(ROOT/'common'/(k+'.vocab')).read_bytes()
        for src,token,next_token,leftmost in [(left,b'[Lean]\n',b'[Rocq]\n',b'def '),
                                              (right,b'[Rocq]\n',None,b'Definition ')]:
            expected=pins.split(token)[1]
            if next_token:expected=expected.split(next_token)[0]
            require(src.read_bytes().split(leftmost+first.encode()+b' :')[0].rstrip()==expected.rstrip(),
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
    head='theorem ' if lean else 'Theorem '
    proof=head+('bend_law ' if src.stem=='BendTrace' else 'elimination_law ')
    first=code[:code.index(proof)].count('\n')+1
    args=['lean','-j2',file.name] if lean else ['rocq','c','-q',file.name]
    # First compile the unaltered isolated check, then introduce one change
    # and insist on a proof error in that theorem, not a syntax error.
    full=code
    done=set()
    for what,a,b,target in MUTATIONS[src.stem]:
        anchor='\n'+head+target+' :'
        code=full[:full.index(proof)] + full[full.index(anchor)+1:]
        require(code[:code.index(anchor)].count(a)==1,('mutation target',what))
        pos=code.index(anchor)+1
        begin=code[:pos].count('\n')+1
        if lean:
            stop=code.index('\n\n',pos)
            suffix='\n\nend '+src.stem+'\n'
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
        loc=re.search(src.stem+r'\.lean:(\d+):\d+: error' if lean else
                      src.stem+r'\.v", line (\d+),',msg)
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
    files=[ROOT/'lean/pinned'/f'{k}.lean' for k in PINS]+[ROOT/'lean'/f'{k}.lean' for k in PARTS]
    names=[]
    for src in files:
        if src.stem in PINS:
            require(digest(src)==PINS[src.stem],('Pinned module changed',src))
        code=src.read_text(encoding='utf8')
        require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b',code),src)
        if src.stem in PARTS:
            require(len(re.findall(r'(?m)^private theorem \w+',code))==PARTS[src.stem][2],'Lean helper count')
        items=re.findall(r'(?m)^theorem (\w+)',code)
        names += [src.stem+'.'+k for k in items]
        shutil.copyfile(src,d/src.name)
        run(d,'lean','-j2','-DwarningAsError=true','-o',src.stem+'.olean',src.name)
        print('Lean',src.stem,len(items),digest(src))
    require(len(names)==len(set(names))==156,'Lean result inventory')
    (d/'Audit.lean').write_text('import BendTrace\n'+''.join('#print axioms '+n+'\n' for n in names))
    lines=run(d,'lean','-DwarningAsError=true','-o','Audit.olean','Audit.lean').splitlines()
    require(len(lines)==len(names),'Lean axiom report')
    for n,line in zip(names,lines):
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
        require(m and m[1]==n and (not m[2] or set(m[2].split(', ')) <=
                {'propext','Quot.sound','Classical.choice'}),line)
        if n.split('.')[0] in PARTS:
            print(line)
    print('PASS 26 named Lean theorems plus 130 from the pinned modules.')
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
        perturb(d,LEAN.with_name('Hyperbola.lean'),True)


def check_rocq(d,mutate):
    print(run(d,'rocq','--version').strip())
    for name in RPINS:
        src=ROOT/'rocq/pinned'/(name+'.v')
        shutil.copyfile(src,d/src.name)
        run(d,'rocq','c','-q',src.name)
    names=[]
    for m in PARTS:
        src=ROOT/'rocq'/(m+'.v')
        code=src.read_text(encoding='utf8')
        require(not re.search(r'\b(Axioms?|Admit|Admitted|admit|Parameters?|Unsafe|Abort|native_compute)\b',code),src)
        shutil.copyfile(src,d/src.name)
        run(d,'rocq','c','-q',src.name)
        items=re.findall(r'(?m)^(?:Lemma|Theorem) (\w+)',code)
        require(len(items)==len(set(items))==PARTS[m][3],'Rocq inventory '+m)
        names.extend(m+'.'+x for x in items)
    require(len(names)==35,'Rocq audit')
    a='Require '+' '.join(PARTS)+'.\n'+''.join('Print Assumptions '+k+'.\n' for k in names)
    (d/'Audit.v').write_text(a)
    msg=run(d,'rocq','c','-q','Audit.v')
    require(msg.count('Closed under the global context')==len(names) and 'Axioms:' not in msg,'Rocq assumptions')
    print('PASS all 35 new Rocq proofs closed under the global context.')
    print(' '.join(names))
    run(d,'rocqchk','-silent','BendTrace')
    print('PASS rocqchk including dependencies.')
    if mutate:
        perturb(d,ROCQ,False)
        perturb(d,ROCQ.with_name('Hyperbola.v'),False)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--only',choices=['lean','rocq','contract'])
    parser.add_argument('--dual',action='store_true',help='Also replay the Lean export in two readers')
    parser.add_argument('--mutate',action='store_true',help='Challenge the proofs with 10 altered claims or definitions')
    args=parser.parse_args()
    common()
    if args.only in (None,'lean'):
        with TemporaryDirectory() as td:
            check_lean(Path(td),args.dual,args.mutate)
    if args.only in (None,'rocq'):
        with TemporaryDirectory() as td:
            check_rocq(Path(td),args.mutate)
