"""Local kernel replay of the robust rounding threshold. Python 3.11+."""
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
import argparse,os,re,shutil,subprocess
ROOT=Path(__file__).resolve().parent
PARENT=['Guard','Reports','Precision']
PARTS={
  "TwoDials": [
    "opposite_law",
    "incidence_law",
    "eleven_law",
    "clocks_law",
    "anchors_law",
    "union_law",
    "incidence_spec",
    "shared_spec",
    "all_slips_law",
    "rivals_law",
    "quarters_law",
    "cancel_law",
    "nearest_law",
    "parent_law"
  ],
  "OneEllipse": [
    "hit_law",
    "shift_law",
    "translate_law",
    "factors_law",
    "transfer_law",
    "anchor_law",
    "forces_law",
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
    pins=(ROOT/'common/B76.sha256').read_text().splitlines()
    require(len(pins)==7,'inherited files')
    for row in pins:
        h,src=row.split()
        require(digest(ROOT/src)==h,src)
    print('PASS pinned quarter-point dependencies from Basket 76')
    inventory=(ROOT/'common/OneEllipse.terms').read_text(encoding='utf8').splitlines()
    names=[k+'.'+s for k in CORE for s in PARTS[k]]
    require(inventory[1::2]==names and len(set(names))==22,'paired names')
    require(len(inventory)==44 and len(set(inventory[::2]))==22 and
        all(re.fullmatch(r'@@ \w+Law',s) for s in inventory[::2]),'inventory ids')
    for k,qty in [('TwoDials',41),('OneEllipse',4)]:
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
        for k in CORE+(['RealDials'] if lang=='rocq' else []):
            f=source(lang,k)
            s=f.read_text(encoding='utf8')
            require(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?)\b',s,re.I),f)
            print('Source',f.name,digest(f))
            if k=='RealDials':continue
            ls=re.findall(r'(?m)^(?:theorem|Lemma|Theorem) (\w+)',s)
            if lang=='lean':require(ls==PARTS[k],(k,ls))
            else:require(ls==PARTS[k],(k,ls))
    print('PASS 22 paired theorem names. Review the interfaces and hypotheses separately.')

TESTS=[
    ('Ask the rival to fit at twelve places','tenPow 11','tenPow 12','eleven_law'),
    ('Move the first secant','4092519351809986','4092519351808986','eleven_law'),
    ('Move the last secant','4088171995026531','4088171995027531','eleven_law'),
    ('Change the width decrement','67008 - 497*i','67008 - 498*i','eleven_law'),
    ('Move the anchor by one trillionth','-86394703248041','-86394703248042','incidence_law'),
    ('Change the ellipse constant by one','-705506244956354464552591371888110387','-705506244956354464552591371888110388','incidence_law'),
    ('Swap a pooled tick for an unwitnessed one','tickT 4 (tickT 6','tickT 5 (tickT 6','eleven_law')
]

def perturb(d,lang):
    lean=lang=='lean'
    full=source(lang,'TwoDials').read_text(encoding='utf8')
    head='theorem ' if lean else 'Theorem '
    header=full[:full.index(head+'opposite_law')]
    suffix='\nend TwoDials\n' if lean else '\n'
    f=d/('CheckChange.lean' if lean else 'CheckChange.v')
    cmd=['lean','-j2',f.name] if lean else ['rocq','c','-q',f.name]
    # A clock change keeps both point sets on their own curves.
    # Testing incidence alone cannot detect that the readings have separated.
    pos=full.index(head+'incidence_law ')
    end=full.index('\n',pos) if lean else full.index('Qed.',pos)+4
    control=header+full[pos:end]+suffix
    require(control.count('67008 - 497*i')==1,'clock control')
    f.write_bytes(control.replace('67008 - 497*i','67008 - 498*i').encode())
    run(d,*cmd)
    print('ACCEPT control',lang,'the altered clock preserves incidence')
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
    (d/'Audit.lean').write_text('import OneEllipse\n'+''.join('#print axioms '+k+'\n' for k in keys))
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
        print('PASS leanchecker and lean4lean for all 22 on the same export',h)
    if mutate:perturb(d,'lean')

def rocqcheck(d,mutate,real):
    print(run(d,'rocq','--version').strip())
    keys=[]
    for k in PARENT+CORE:
        src=source('rocq',k)
        shutil.copyfile(src,d/src.name)
        run(d,'rocq','c','-q',src.name)
        if k in CORE:keys.extend(k+'.'+x for x in re.findall(r'(?m)^(?:Lemma|Theorem) (\w+)',src.read_text()))
    require(len(keys)==len(set(keys))==22,'Rocq inventory')
    (d/'Audit.v').write_text('Require TwoDials OneEllipse.\n'+''.join('Print Assumptions '+k+'.\n' for k in keys))
    report=run(d,'rocq','c','-q','Audit.v')
    require(report.count('Closed under the global context')==len(keys) and 'Axioms:' not in report,'Rocq assumptions')
    print('PASS all 22 new Rocq core proofs closed.')
    print(' '.join(keys))
    run(d,'rocqchk','-silent','OneEllipse')
    print('PASS rocqchk including dependencies.')
    if mutate:perturb(d,'rocq')
    if real:
        realcheck(d)

def realcheck(d):
    f=source('rocq','RealDials')
    shutil.copyfile(f,d/f.name)
    run(d,'rocq','c','-q',f.name)
    keys=["real_threshold","real_exclusion","scale_window","real_proper","rational_window","rational_curve","real_parent","real_rival","only_from_twelve"]
    (d/'Bridge.v').write_text('Require RealDials.\n'+''.join('Print Assumptions RealDials.'+k+'.\n' for k in keys))
    msg=run(d,'rocq','c','-q','Bridge.v')
    allowed={'ClassicalDedekindReals.sig_forall_dec','FunctionalExtensionality.functional_extensionality_dep'}
    reports=msg.split('Axioms:')[1:]
    require(len(reports)==9,'real assumptions')
    for key,report in zip(keys,reports):
        require(set(re.findall(r'(?m)^([\w.]+)\s*:',report))==allowed,key)
        print('RealDials.'+key,report.strip())
    run(d,'rocqchk','-silent','RealDials')
    print('PASS separate standard real-number specialization, including rocqchk.')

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
