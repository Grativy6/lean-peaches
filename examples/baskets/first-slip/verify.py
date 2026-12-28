"""Local kernel replay of the robust rounding threshold. Python 3.11+."""
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
import argparse,os,re,shutil,subprocess
ROOT=Path(__file__).resolve().parent
PARENT=['TenGuard','TenReports','BorrowedDigit']
PARTS={
  "ClockData": [
    "four_law",
    "last_law",
    "edge_law",
    "hyperbola_law",
    "ellipse_law"
  ],
  "ClockSigns": [
    "shift_law",
    "combine_law",
    "cast_positive",
    "positive_law",
    "interval_law",
    "boundary_law",
    "decreasing_law",
    "at_law",
    "bracket_law",
    "small_law",
    "worst_law",
    "cut_law",
    "offset_law",
    "unique_law"
  ],
  "FirstSlip": [
    "both_law",
    "first_four_law",
    "last_law",
    "adjacent_law",
    "safe_law",
    "zero_law",
    "map_cut_law",
    "shared_law",
    "failure_law",
    "exact_law",
    "nonempty_law"
  ],
  "FirstBoundary": [
    "source_law",
    "bands_law",
    "rounding_law",
    "radix_law",
    "root_law"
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
    pins=(ROOT/'common/B78.sha256').read_text().splitlines()
    require(len(pins)==8,'inherited files')
    for row in pins:
        h,src=row.split()
        require(digest(ROOT/src)==h,src)
    print('PASS pinned dependencies from Basket 78')
    inventory=(ROOT/'common/FirstSlip.terms').read_text(encoding='utf8').splitlines()
    names=[k+'.'+s for k in CORE for s in PARTS[k]]
    require(inventory[1::2]==names and len(set(names))==35,'paired names')
    require(len(inventory)==70 and len(set(inventory[::2]))==35 and
        all(re.fullmatch(r'@@ \w+Law',s) for s in inventory[::2]),'inventory ids')
    for k,qty in [('ClockData',28),('ClockSigns',3),('FirstBoundary',9)]:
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
        for k in CORE:
            f=source(lang,k)
            s=f.read_text(encoding='utf8')
            require(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?)\b',s,re.I),f)
            print('Source',f.name,digest(f))
            ls=re.findall(r'(?m)^(?:theorem|Lemma|Theorem) (\w+)',s)
            if lang=='lean':require(ls==PARTS[k],(k,ls))
            else:require(ls==PARTS[k]+(['real_cutoff'] if k=='FirstBoundary' else []),(k,ls))
    print('PASS 35 paired theorem names. Review the interfaces and hypotheses separately.')

TESTS=[
    ('Widen the four early windows','windowSize : Zed :=\n  19','windowSize : Zed :=\n  200','four_law'),
    ('Change the last sample clock','lowGap coordY 9942 (zy readt)','lowGap coordY 9941 (zy readt)','edge_law'),
    ('Move the quadratic constant','225856570179758560000000000000000000000','225856570179758560000000000000000000001','edge_law'),
    ('Drop one report step','zy readt - 1','zy readt - 0','ellipse_law'),
    ('Pull the ellipse back to the centers','stepI * zx p + s','stepI * zx p + 0*s','ellipse_law'),
    ('Change the direction of the adjacent step','zy readt - 1','zy readt + 1','ellipse_law'),
    ('Double the nominal timing scale','100000000000*i','200000000000*i','last_law')
]

def perturb(d,lang):
    lean=lang=='lean'
    full=source(lang,'ClockData').read_text(encoding='utf8')
    head='theorem ' if lean else 'Theorem '
    header=full[:full.index(head+'four_law')]
    suffix='\nend ClockData\n' if lean else '\n'
    f=d/('CheckChange.lean' if lean else 'CheckChange.v')
    cmd=['lean','-j2',f.name] if lean else ['rocq','c','-q',f.name]
    done=set()
    for label,a,b,target in TESTS:
        pos=full.index(head+target+' ')
        end=full.index('\n\n',pos) if lean and '\n\n' in full[pos:full.index('\nend ClockData',pos)] else full.index('\nend ClockData',pos) if lean else full.index('Qed.',pos)+4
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
    (d/'Audit.lean').write_text('import FirstBoundary\n'+''.join('#print axioms '+k+'\n' for k in keys))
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
        print('PASS leanchecker and lean4lean for all 35 on the same export',h)
    if mutate:perturb(d,'lean')

def rocqcheck(d,mutate):
    print(run(d,'rocq','--version').strip())
    keys=[]
    for k in PARENT+['RealTen']+CORE:
        src=source('rocq',k)
        shutil.copyfile(src,d/src.name)
        run(d,'rocq','c','-q',src.name)
        if k in CORE: keys.extend(k+'.'+x for x in PARTS[k])
    keys.append('FirstBoundary.real_cutoff')
    require(len(keys)==len(set(keys))==36,'Rocq inventory')
    (d/'Audit.v').write_text('Require ClockData ClockSigns FirstSlip FirstBoundary.\n'+''.join(
        'Goal True. Proof. idtac "CHECK '+k+'". exact I. Qed.\nPrint Assumptions '+k+'.\n' for k in keys))
    msg=run(d,'rocq','c','-q','Audit.v')
    reports=msg.split('CHECK ')[1:]
    require(len(reports)==len(keys),'reports')
    for key,r in zip(keys,reports):
        name,report=r.split('\n',1)
        require(name.strip()==key,name)
        print(key,report.strip())
        if key.startswith('ClockData.') or key=='FirstBoundary.radix_law':
            require(report.strip()=='Closed under the global context',key)
        else:
            allowed={'ClassicalDedekindReals.sig_forall_dec','FunctionalExtensionality.functional_extensionality_dep'}
            if key=='FirstBoundary.real_cutoff':allowed.add('ClassicalDedekindReals.sig_not_dec')
            require(set(re.findall(r'(?m)^([\w.]+)\s*:',report.split('Axioms:',1)[1]))==allowed,key)
    run(d,'rocqchk','-silent','FirstBoundary')
    print('PASS rocqchk on the real conclusion and its dependencies. All six integer results closed.')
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
