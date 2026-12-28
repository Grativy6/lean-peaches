"""Local kernel replay of the robust rounding threshold. Python 3.11+."""
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
import argparse,os,re,shutil,subprocess
ROOT=Path(__file__).resolve().parent
PARTS={
  "TimedGuard": [
    "minor_law",
    "pencil_law",
    "incidence_law",
    "determinant_law",
    "subtract_band",
    "positive_band",
    "multiply_band",
    "separate_band",
    "x_band",
    "y_band",
    "k_band",
    "turn_band",
    "tilt_band",
    "ray_law",
    "signs_law",
    "guard_law",
    "scale_band",
    "kernel_law",
    "uniqueness_law"
  ],
  "TimedReports": [
    "reference_law",
    "rivals_law",
    "coarse_law",
    "band_law",
    "decimal_law",
    "eleven_law",
    "schedule_law",
    "one_step_law"
  ],
  "Timing": [
    "containment_law",
    "refinement_law",
    "twelve_law",
    "unique_report_law",
    "fixed_box_law",
    "eleven_boxes_law",
    "eleven_fit_law",
    "schedule_exists_law",
    "sharp_law"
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
        require(r.returncode==0 and not re.search(r'warning[: ]|\badmitted\b|sorryAx',msg,re.I),(cmd,msg[:850],msg[-380:]))
    return msg

def source(lang,k):
    return ROOT/lang/(k+('.lean' if lang=='lean' else '.v'))

def common():
    inventory=(ROOT/'common/Timing.terms').read_text(encoding='utf8').splitlines()
    names=[k+'.'+s for k in CORE for s in PARTS[k]]
    require(inventory[1::2]==names and len(set(names))==36,'paired names')
    require(len(inventory)==72 and len(set(inventory[::2]))==36 and
        all(re.fullmatch(r'@@ \w+Law',s) for s in inventory[::2]),'inventory ids')
    for k,qty in [('TimedGuard',33),('TimedReports',26)]:
        spec=(ROOT/'common'/(k+'.terms')).read_text(encoding='utf8').split('@@ ')[1:]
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
        for k in CORE+(['RealTiming'] if lang=='rocq' else []):
            f=source(lang,k)
            s=f.read_text(encoding='utf8')
            require(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?)\b',s,re.I),f)
            print('Source',f.name,digest(f))
            if k=='RealTiming':continue
            ls=re.findall(r'(?m)^(?:theorem|Lemma|Theorem) (\w+)',s)
            if lang=='lean':require(ls==PARTS[k],(k,ls))
            else:require([x for x in ls if x not in ('opposite','vanish')]==PARTS[k],(k,ls))
    print('PASS 36 paired theorem names. Review the interfaces and hypotheses separately.')

TESTS=[
    ('Use a quarter-step instead of 12.5 percent','reference 125 centerq','reference 250 centerq','reference_law'),
    ('Alter the width decrement','1396000 - 497*i','1396000 - 498*i','reference_law'),
    ('Move the middle observation forward one tick','rawX 444','rawX 445','eleven_law'),
    ('Move the middle observation back one tick','rawY 444','rawY 443','eleven_law'),
    ('Reverse the neighboring precision control','isLate 445 late2','isLate 444 late2','one_step_law'),
    ('Move the hyperbola to the ellipse reading','-86420010813616','-86420010813617','rivals_law'),
    ('Move the ellipse to the hyperbola reading','-86420010813617','-86420010813616','rivals_law'),
    ('Ask the coarser twins to agree at eleven places','tenPow 10','tenPow 11','ten')
]

def perturb(d,lang):
    lean=lang=='lean'
    full=source(lang,'TimedReports').read_text(encoding='utf8')
    head='theorem ' if lean else 'Theorem '
    header=full[:full.index(head+'reference_law')]
    suffix='\nend TimedReports\n' if lean else '\n'
    f=d/('CheckChange.lean' if lean else 'CheckChange.v')
    cmd=['lean','-j2',f.name] if lean else ['rocq','c','-q',f.name]
    done=set()
    for label,a,b,target in TESTS:
        if target=='ten':
            excerpt=('theorem ten : samePrint (tenPow 10) := by\n  unfold samePrint onePoint shareAt bothI strictRound strictI\n  decide' if lean else
                    'Theorem ten : samePrint (tenPow 10%nat).\nProof. unfold samePrint,onePoint,shareAt,bothI,strictRound,strictI. repeat split;vm_compute;reflexivity. Qed.')
        else:
            pos=full.index(head+target+' ')
            end=re.search(r'\n\n|\nend TimedReports',full[pos:]).start()+pos if lean else full.index('Qed.',pos)+4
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
        require(loc and start<int(loc[1])<=stop,('unexpected rejection',label,start,stop,msg[:480]))
        print('REJECT',lang,label,'at proof line',loc[1])

def leancheck(d,dual,mutate):
    shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
    version=run(d,'lean','--version').strip()
    require('4.37.0-rc1' in version,version)
    print(version)
    keys=[]
    for k in CORE:
        src=source('lean',k)
        shutil.copyfile(src,d/src.name)
        run(d,'lean','-j2','-DwarningAsError=true','-o',k+'.olean',src.name)
        keys.extend(k+'.'+x for x in PARTS[k])
    (d/'Audit.lean').write_text('import Timing\n'+''.join('#print axioms '+k+'\n' for k in keys))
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
        print('PASS leanchecker and lean4lean for all 36 on the same export',h)
    if mutate:perturb(d,'lean')

def rocqcheck(d,mutate,real):
    print(run(d,'rocq','--version').strip())
    keys=[]
    for k in CORE:
        src=source('rocq',k)
        shutil.copyfile(src,d/src.name)
        run(d,'rocq','c','-q',src.name)
        keys.extend(k+'.'+x for x in re.findall(r'(?m)^(?:Lemma|Theorem) (\w+)',src.read_text()))
    require(len(keys)==len(set(keys))==38,'Rocq inventory')
    (d/'Audit.v').write_text('Require TimedGuard TimedReports Timing.\n'+''.join('Print Assumptions '+k+'.\n' for k in keys))
    report=run(d,'rocq','c','-q','Audit.v')
    require(report.count('Closed under the global context')==len(keys) and 'Axioms:' not in report,'Rocq assumptions')
    print('PASS all 38 Rocq core proofs closed, including helpers.')
    print(' '.join(keys))
    run(d,'rocqchk','-silent','Timing')
    print('PASS rocqchk including dependencies.')
    if mutate:perturb(d,'rocq')
    if real:
        realcheck(d)

def realcheck(d):
    f=source('rocq','RealTiming')
    shutil.copyfile(f,d/f.name)
    run(d,'rocq','c','-q',f.name)
    keys=['real_threshold','eleven_real','real_boxes','real_unique','eleven_unique']
    (d/'Bridge.v').write_text('Require RealTiming.\n'+''.join('Print Assumptions RealTiming.'+k+'.\n' for k in keys))
    msg=run(d,'rocq','c','-q','Bridge.v')
    allowed={'ClassicalDedekindReals.sig_forall_dec','FunctionalExtensionality.functional_extensionality_dep'}
    reports=msg.split('Axioms:')[1:]
    require(len(reports)==5,'real assumptions')
    for key,report in zip(keys,reports):
        require(set(re.findall(r'(?m)^([\w.]+)\s*:',report))==allowed,key)
        print('RealTiming.'+key,report.strip())
    run(d,'rocqchk','-silent','RealTiming')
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
