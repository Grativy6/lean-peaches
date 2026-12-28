"""Local kernel replay of the integer sign certificate. Python 3.11+."""
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
import argparse,os,re,shutil,subprocess
ROOT=Path(__file__).resolve().parent
PARENT=[]
PARTS={
  "Lattice": [],
  "Fence": [
    "pass0_law",
    "pass1_law",
    "pass2_law",
    "pass3_law",
    "pass4_law",
    "pass5_law",
    "pass6_law",
    "pass7_law"
  ],
  "GridOrder": [
    "scale_law",
    "blend_law",
    "interpolate_law",
    "same_sign_law",
    "line_law",
    "order_law",
    "strip_law",
    "tree_law"
  ],
  "FineGrid": [
    "aligned_law"
  ]
}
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
    ledger={}
    for lang in ['lean','rocq']:
        ledger[lang]=source(lang,'Fence').read_text().split('range0 : Cover')[1].split('pass0_law')[0]
        for k in CORE:
            f=source(lang,k)
            s=f.read_text(encoding='utf8')
            require(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?)\b',s,re.I),f)
            print('Source',f.name,digest(f))
            ls=re.findall(r'(?m)^(?:theorem|Lemma|Theorem) (\w+)',s)
            if lang=='lean':require(ls==PARTS[k],(k,ls))
            else:require(ls==PARTS[k],(k,ls))
    def entries(x):return re.findall(r'(?:join|leaf) [^\n)]+',x)
    require(entries(ledger['lean'])==entries(ledger['rocq']),'ledger mismatch')
    require(ledger['lean'].count('(leaf ')==1164 and ledger['lean'].count('(join ')==1156,'tree sizes')
    print('PASS matching tables, 1164 leaves, 1156 splits. Review hypotheses separately.')

TESTS=[
    ('Zero denominator','leaf 359 147 310340907117','leaf 359 0 310340907117','pass0_law'),
    ('Shift the first line by one','leaf 359 147 310340907117','leaf 359 147 310340907118','pass0_law'),
    ('Change the coefficient of the second line','leaf 3971 1626','leaf 3972 1626','pass0_law'),
    ('Reverse a row interval','join (-173240622)','join (-173241304)','pass0_law'),
    ('Shift another intercept','730463449681','730463449682','pass0_law'),
    ('Use a different scale','check 2000000 ','check 2000001 ','pass0_law'),
    ('Flatten a strip','leaf 3866 1583','leaf 0 1583','pass0_law')
]

def perturb(d,lang):
    lean=lang=='lean'
    full=source(lang,'Fence').read_text(encoding='utf8')
    head='theorem ' if lean else 'Theorem '
    header=full[:full.index('def range1' if lean else 'Definition range1')]
    suffix='\nend Fence\n' if lean else '\n'
    f=d/('CheckChange.lean' if lean else 'CheckChange.v')
    cmd=['lean','-j2',f.name] if lean else ['rocq','c','-q',f.name]
    done=set()
    for label,a,b,target in TESTS:
        pos=full.index(head+target+' ')
        end=full.index('\n\n',pos) if lean else full.index('Qed.',pos)+4
        excerpt=full[pos:end]
        code=header+excerpt+suffix
        start=header.count('\n')+1
        stop=start+excerpt.count('\n')
        require(code.count(a)==1,('edit not unique',a))
        if target not in done:
            f.write_bytes(code.encode())
            run(d,*cmd);done.add(target)
        f.write_bytes(code.replace(a,b).encode())
        msg=run(d,*cmd,negative=True)
        loc=re.search(r'CheckChange\.lean:(\d+):\d+: error' if lean else r'CheckChange\.v", line (\d+),',msg)
        require(loc and start<=int(loc[1])<=stop,('unexpected rejection',label,start,stop,msg[:480]))
        print('REJECT',lang,label,'at proof line',loc[1])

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
    (d/'Audit.lean').write_text('import FineGrid\n'+''.join('#print axioms '+k+'\n' for k in keys))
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
        print('PASS leanchecker and lean4lean for all integer results on the same export',h)
    if mutate:perturb(d,'lean')

def rocqcheck(d,mutate):
    print(run(d,'rocq','--version').strip())
    keys=[]
    for k in PARENT+CORE:
        src=source('rocq',k)
        shutil.copyfile(src,d/src.name)
        run(d,'rocq','c','-q',src.name)
        if k in CORE: keys.extend(k+'.'+x for x in PARTS[k])
    require(len(keys)==len(set(keys))==17,'Rocq inventory')
    (d/'Audit.v').write_text('Require Lattice Fence GridOrder FineGrid.\n'+''.join('Print Assumptions '+k+'.\n' for k in keys))
    report=run(d,'rocq','c','-q','Audit.v')
    require(report.count('Closed under the global context')==len(keys) and 'Axioms:' not in report,'Rocq assumptions')
    print('PASS all',len(keys),'integer proofs closed in Rocq.')
    print(' '.join(keys))
    run(d,'rocqchk','-silent','FineGrid')
    print('PASS rocqchk on the integer result with the entire grid.')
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
