"""Local kernel replay of the sealed question sheets in the known-pool experiment. Python 3.11+."""
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
import argparse,os,re,shutil,subprocess
ROOT=Path(__file__).resolve().parent
PARENT=["Layouts","ThreeMarks","PrivateLabels","Petals","Sunflower","Candidates","Inspect","SmallMessages","LocalTalk","FourReplies","ColorCover","Panel","Barriers","Atlas","Stops"]
PARTS={"ThreeAnswers":["coloring_law","triangle_law"],"PairsTable":["start_law","table_law","join_law","seat_law"],"PrivateRow":["slots_law","lift_law","obstruction_law"],"QuestionSheets":["count_law","short_law","drop_law","lower_law"],"SixBits":["length_law","free_law","trials_law","hit_law","succeeds_law"]}
CORE=list(PARTS)

def require(ok,msg):
    if not ok:raise ValueError(msg)

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def run(d,*cmd,stream=subprocess.PIPE,negative=False):
    r=subprocess.run(cmd,cwd=d,env=dict(os.environ,LEAN_PATH=str(d)),
                     stdout=stream,stderr=subprocess.PIPE,timeout=2400)
    msg=((r.stdout or b'')+r.stderr).decode('utf8','replace')
    if negative:
        require(r.returncode!=0 and re.search(r'\berror[:( ]',msg,re.I),(cmd,msg[:600]))
        require(not re.search(r'syntax error|unexpected token|unexpected identifier|unknown identifier|unknown constant|parser error|heartbeat|timed out|timeout',msg,re.I),('not a proof rejection',msg[:600]))
    else:
        require(r.returncode==0 and not re.search(r'warning[: ]|\badmitted\b|sorryAx',msg,re.I),(cmd,msg[:850],msg[-470:]))
    return msg

def source(lang,k):
    return ROOT/lang/(k+('.lean' if lang=='lean' else '.v'))

def common():
    for lang in ['lean','rocq']:
        for k in CORE:
            f=source(lang,k)
            s=f.read_text(encoding='utf8')
            require(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?)\b',s,re.I),f)
            print('Source',f.name,digest(f))
            ls=re.findall(r'(?m)^(?:theorem|Lemma|Theorem) (\w+)',s)
            if lang=='lean':require(ls==PARTS[k],(k,ls))
            else:require(sorted(ls)==sorted(PARTS[k]),(k,ls))
    print('PASS 18 finite statements in each language.')

# Each control has a true baseline and a single false replacement.
# The check demands a proof failure inside that very statement, in each language.
TESTS=[
  ['Two colors force a monochrome edge in a triangle','paints [3,5,6]','paints [3,5]'],
  ['Scene 0 and 24 share slot zero but not one','stuck 0 0 24 0','stuck 1 0 24 0'],
  [
    "Pool 447, reject swapped core 43 to 46",
    "sameCode (decode 447 (replies (form 447) [47,59,171,299])) (447,43)",
    "sameCode (decode 447 (replies (form 447) [47,59,171,299])) (447,46)"
  ],
  [
    "Pool 447, reject swapped core 46 to 58",
    "sameCode (decode 447 (replies (form 447) [302,174,62,47])) (447,46)",
    "sameCode (decode 447 (replies (form 447) [302,174,62,47])) (447,58)"
  ],
  [
    "Pool 447, reject swapped core 58 to 170",
    "sameCode (decode 447 (replies (form 447) [59,62,186,314])) (447,58)",
    "sameCode (decode 447 (replies (form 447) [59,62,186,314])) (447,170)"
  ],
  [
    "Pool 447, reject swapped core 170 to 298",
    "sameCode (decode 447 (replies (form 447) [426,186,174,171])) (447,170)",
    "sameCode (decode 447 (replies (form 447) [426,186,174,171])) (447,298)"
  ],
  [
    "Pool 447, reject swapped core 298 to 43",
    "sameCode (decode 447 (replies (form 447) [299,302,314,426])) (447,298)",
    "sameCode (decode 447 (replies (form 447) [299,302,314,426])) (447,43)"
  ],
  [
    "Pool 831, reject swapped core 46 to 58",
    "sameCode (decode 831 (replies (form 831) [558,302,62,47])) (831,46)",
    "sameCode (decode 831 (replies (form 831) [558,302,62,47])) (831,58)"
  ],
  [
    "Pool 958, reject swapped core 424 to 808",
    "sameCode (decode 958 (replies (form 958) [936,440,428,426])) (958,424)",
    "sameCode (decode 958 (replies (form 958) [936,440,428,426])) (958,808)"
  ],
  [
    "Pool 2033, reject swapped core 1440 to 417",
    "sameCode (decode 2033 (replies (form 2033) [1441,1456,1504,1952])) (2033,1440)",
    "sameCode (decode 2033 (replies (form 2033) [1441,1456,1504,1952])) (2033,417)"
  ]
]

def perturb(d,lang):
    lean=lang=='lean'
    header=('import SixBits\nopen Inspect QuestionSheets SixBits Barriers\n' if lean else
        'From Stdlib Require Import NArith List.\nRequire Import Inspect QuestionSheets SixBits Barriers.\nImport ListNotations.\nOpen Scope N_scope.\n')
    f=d/('CheckChange.lean' if lean else 'CheckChange.v')
    cmd=['lean','-j2',f.name] if lean else ['rocq','c','-q',f.name]
    for label,a,b in TESTS:
        def code(s):
            return header+('example : '+s+' = true := by decide +kernel\n' if lean else
                           'Example tested : '+re.sub(r'\[[0-9,]+\]',lambda m:m[0].replace(',',';'),s)+' = true. Proof. vm_compute. reflexivity. Qed.\n')
        f.write_text(code(a),encoding='utf8')
        run(d,*cmd)
        f.write_text(code(b),encoding='utf8')
        msg=run(d,*cmd,negative=True)
        loc=re.search(r'CheckChange\.lean:(\d+):\d+: error' if lean else r'CheckChange\.v", line (\d+),',msg)
        require(loc and int(loc[1])==1+header.count('\n'),('wrong rejection',label,msg[:320]))
        print('REJECT',lang,label)

def leancheck(d,dual,mutate):
    shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
    version=run(d,'lean','--version').strip()
    require('4.37.0-rc1' in version,version)
    print(version)
    keys=[]
    for k in PARENT+CORE:
        src=source('lean',k)
        shutil.copyfile(src,d/src.name)
        run(d,'lean','-j2','-DwarningAsError=true','-o',k+'.olean',src.name)
        keys.extend(k+'.'+x for x in PARTS.get(k,[]))
    (d/'Audit.lean').write_text('import SixBits\n'+''.join('#print axioms '+k+'\n' for k in keys))
    info=run(d,'lean','-o','Audit.olean','Audit.lean').strip().splitlines()
    require(len(info)==len(keys),'Lean inventory')
    for key,row in zip(keys,info):
        print(row)
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",row)
        require(m and m[1]==key and (not m[2] or set(m[2].split(', '))<={'propext','Classical.choice','Quot.sound'}),key)
    if dual:
        dest=d/'terms.ndjson'
        with dest.open('xb') as f:run(d,'leanexport','Audit','--',*keys,stream=f)
        h=digest(dest)
        require('Lean default kernel accepts' in run(d,'leanchecker','--from-export',str(dest)),'kernel')
        msg=run(d,'lean4lean','-v','--import',str(dest))
        added={l.split('adding thmDecl ',1)[1].split()[0] for l in msg.splitlines() if 'adding thmDecl ' in l}
        require(set(keys)<=added and h==digest(dest),'second reader')
        print('PASS leanchecker and lean4lean for all mask results on the same export',h)
    if mutate:perturb(d,'lean')

def rocqcheck(d,mutate):
    print(run(d,'rocq','--version').strip())
    keys=[]
    for k in PARENT+CORE:
        src=source('rocq',k)
        shutil.copyfile(src,d/src.name)
        run(d,'rocq','c','-q',src.name)
        if k in CORE: keys.extend(k+'.'+x for x in PARTS[k])
    require(len(keys)==len(set(keys))==18,'Rocq inventory')
    (d/'Audit.v').write_text('Require ThreeAnswers PairsTable PrivateRow QuestionSheets SixBits.\n'+''.join('Print Assumptions '+k+'.\n' for k in keys))
    report=run(d,'rocq','c','-q','Audit.v')
    require(report.count('Closed under the global context')==len(keys) and 'Axioms:' not in report,'Rocq assumptions')
    print('PASS all',len(keys),'mask proofs closed in Rocq.')
    print(' '.join(keys))
    run(d,'rocqchk','-silent','SixBits')
    print('PASS rocqchk on the finite result.')
    if mutate:perturb(d,'rocq')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--only',choices=['lean','rocq','contract'])
    p.add_argument('--dual',action='store_true')
    p.add_argument('--mutate',action='store_true')
    a=p.parse_args()
    common()
    if a.only in (None,'lean'):
        with TemporaryDirectory() as tmp:leancheck(Path(tmp),a.dual,a.mutate)
    if a.only in (None,'rocq'):
        with TemporaryDirectory() as tmp:rocqcheck(Path(tmp),a.mutate)
