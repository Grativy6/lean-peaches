"""Local kernel replay of the robust rounding threshold. Python 3.11+."""
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
import argparse,os,re,shutil,subprocess
ROOT=Path(__file__).resolve().parent
PARENT=['Guard','Reports','Precision','TwoDials','OneEllipse']
PARTS={
  "GridDuel": [
    "proper_law",
    "split_law",
    "barred_law",
    "prior_law",
    "incidence_law",
    "eleven_law",
    "layout_law",
    "cover_law",
    "bound_spec",
    "prior_spec",
    "incidence_spec",
    "all_slips_law",
    "duel_law",
    "report_law"
  ],
  "FourHoldouts": [
    "expand_law",
    "rectangle_law",
    "exclusion_law",
    "full_grid_law",
    "precision_law"
  ]
}
CORE=list(PARTS)

def require(ok,msg):
    if not ok:raise ValueError(msg)

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def run(d,*cmd,stream=subprocess.PIPE,negative=False):
    r=subprocess.run(cmd,cwd=d,env=dict(os.environ,LEAN_PATH=str(d)),
                     stdout=stream,stderr=subprocess.PIPE,timeout=390)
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
    pins=(ROOT/'common/B79.sha256').read_text().splitlines()
    require(len(pins)==12,'inherited files')
    for row in pins:
        h,src=row.split()
        require(digest(ROOT/src)==h,src)
    print('PASS pinned dependencies from Baskets 76 and 79')
    inventory=(ROOT/'common/FourHoldouts.terms').read_text(encoding='utf8').splitlines()
    names=[k+'.'+s for k in CORE for s in PARTS[k]]
    require(inventory[1::2]==names and len(set(names))==19,'paired names')
    require(len(inventory)==38 and len(set(inventory[::2]))==19 and
        all(re.fullmatch(r'@@ \w+Law',s) for s in inventory[::2]),'inventory ids')
    for k,qty in [('GridDuel',41),('FourHoldouts',4)]:
        spec=(ROOT/'common'/(k+'.defs')).read_text(encoding='utf8').split('@@ ')[1:]
        require(len(spec)==qty and len(set(x.split()[0] for x in spec))==qty,k)
        for lang in ['lean','rocq']:
            code=source(lang,k).read_text(encoding='utf8')
            for literal in spec:
                header,body=literal.strip().split('\n',1)
                if lang=='rocq':header=header.replace('Nat','nat').replace('Bool','bool')
                prefix='def ' if lang=='lean' else 'Definition '
                suffix='\n' if lang=='lean' else '.\n'
                require(code.count(prefix+header+' :=\n'+body+suffix)==1,(k,lang,header))
        print('PASS',k,qty,'shared definition headers and bodies')
    for lang in ['lean','rocq']:
        for k in CORE+(['RealHoldouts'] if lang=='rocq' else []):
            f=source(lang,k)
            s=f.read_text(encoding='utf8')
            require(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?)\b',s,re.I),f)
            print('Source',f.name,digest(f))
            if k=='RealHoldouts':continue
            ls=re.findall(r'(?m)^(?:theorem|Lemma|Theorem) (\w+)',s)
            if lang=='lean':require(ls==PARTS[k],(k,ls))
            else:require(ls==PARTS[k],(k,ls))
    print('PASS 19 paired theorem names. Review the interfaces and hypotheses separately.')

TESTS=[
    ('Require the new rival at twelve places','tenPow 11','tenPow 12','eleven_law'),
    ('Change one new secant','4092519351843373232','4092519350843373232','eleven_law'),
    ('Change one original secant','4092519351809986842','4092519352809986842','prior_law'),
    ('Replace miss 17 by tick 18','tickT 17 (tickT 19','tickT 18 (tickT 19','barred_law'),
    ('Replace miss 46 by tick 45','tickT 46 (tickT 47 (nilT','tickT 45 (tickT 47 (nilT','barred_law'),
    ('Move the new anchor by one trillionth','-86394703248038','-86394703248039','incidence_law'),
    ('Change the replacement constant by one','-69326980413825972810059832129835615514887','-69326980413825972810059832129835615514888','incidence_law')
]

def perturb(d,lang):
    lean=lang=='lean'
    full=source(lang,'GridDuel').read_text(encoding='utf8')
    head='theorem ' if lean else 'Theorem '
    header=full[:full.index(head+'proper_law')]
    suffix='\nend GridDuel\n' if lean else '\n'
    f=d/('CheckChange.lean' if lean else 'CheckChange.v')
    cmd=['lean','-j2',f.name] if lean else ['rocq','c','-q',f.name]
    # A secant change keeps both point sets on their own curves.
    # Testing incidence alone cannot detect that the readings have separated.
    pos=full.index(head+'incidence_law ')
    end=full.index('\n',pos) if lean else full.index('Qed.',pos)+4
    control=header+full[pos:end]+suffix
    require(control.count('4092519351843373232')==1,'secant control')
    f.write_bytes(control.replace('4092519351843373232','4092519350843373232').encode())
    run(d,*cmd)
    print('ACCEPT control',lang,'the altered secant preserves incidence')
    done=set()
    for label,a,b,target in TESTS:
        pos=full.index(head+target+' ')
        end=full.index('\n',pos) if lean else full.index('Qed.',pos)+4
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
    (d/'Audit.lean').write_text('import FourHoldouts\n'+''.join('#print axioms '+k+'\n' for k in keys))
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
        print('PASS leanchecker and lean4lean for all 19 on the same export',h)
    if mutate:perturb(d,'lean')

def rocqcheck(d,mutate,real):
    print(run(d,'rocq','--version').strip())
    keys=[]
    for k in PARENT+CORE:
        src=source('rocq',k)
        shutil.copyfile(src,d/src.name)
        run(d,'rocq','c','-q',src.name)
        if k in CORE:keys.extend(k+'.'+x for x in re.findall(r'(?m)^(?:Lemma|Theorem) (\w+)',src.read_text()))
    require(len(keys)==len(set(keys))==19,'Rocq inventory')
    (d/'Audit.v').write_text('Require GridDuel FourHoldouts.\n'+''.join('Print Assumptions '+k+'.\n' for k in keys))
    report=run(d,'rocq','c','-q','Audit.v')
    require(report.count('Closed under the global context')==len(keys) and 'Axioms:' not in report,'Rocq assumptions')
    print('PASS all 19 new Rocq core proofs closed.')
    print(' '.join(keys))
    if not real:
        run(d,'rocqchk','-silent','FourHoldouts')
        print('PASS rocqchk including dependencies.')
    if mutate:perturb(d,'rocq')
    if real:
        realcheck(d)

def realcheck(d):
    pr=source('rocq','RealDials')
    shutil.copyfile(pr,d/pr.name)
    run(d,'rocq','c','-q',pr.name)
    f=source('rocq','RealHoldouts')
    shutil.copyfile(f,d/f.name)
    run(d,'rocq','c','-q',f.name)
    keys=["all_threshold","all_exclusion","all_proper","old_fit","old_excluded","old_iff","clock_iff","all_parent","all_rival","grid_iff"]
    (d/'Bridge.v').write_text('Require RealHoldouts.\n'+''.join('Print Assumptions RealHoldouts.'+k+'.\n' for k in keys))
    msg=run(d,'rocq','c','-q','Bridge.v')
    allowed={'ClassicalDedekindReals.sig_forall_dec','FunctionalExtensionality.functional_extensionality_dep'}
    reports=msg.split('Axioms:')[1:]
    require(len(reports)==10,'real assumptions')
    for key,report in zip(keys,reports):
        require(set(re.findall(r'(?m)^([\w.]+)\s*:',report))==allowed,key)
        print('RealHoldouts.'+key,report.strip())
    run(d,'rocqchk','-silent','RealHoldouts')
    print('PASS rocqchk over RealHoldouts and its dependencies, including the abstract core.')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--only',choices=['lean','rocq','contract'])
    p.add_argument('--dual',action='store_true')
    p.add_argument('--mutate',action='store_true')
    p.add_argument('--real',action='store_true')
    a=p.parse_args()
    common()
    if a.only in (None,'lean'):
        with TemporaryDirectory() as tmp:leancheck(Path(tmp),a.dual,a.mutate)
    if a.only in (None,'rocq'):
        with TemporaryDirectory() as tmp:rocqcheck(Path(tmp),a.mutate,a.real)
