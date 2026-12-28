"""Local kernel replay of the robust rounding threshold. Python 3.11+."""
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
import argparse,os,re,shutil,subprocess
ROOT=Path(__file__).resolve().parent
PARENT=['Guard','Reports']
PARTS={
  "Sweep": [
    "increment_law",
    "rotate_law",
    "chord_law",
    "opposite_law",
    "signs_law",
    "switch_law"
  ],
  "BandCases": [
    "add_band",
    "bounds_law",
    "interpolate_law",
    "signed_band",
    "tri_band",
    "slope_law",
    "push_law",
    "corners_law",
    "order_law",
    "summit_law",
    "box_law"
  ],
  "DialSets": [
    "seven_table",
    "seven_corner",
    "seven_rivals",
    "seven_shared",
    "eight_table",
    "eight_corner",
    "eight_rivals",
    "eight_shared",
    "nine_table",
    "nine_corner",
    "nine_rivals",
    "nine_shared"
  ],
  "OneCorner": [
    "cells_law",
    "seven_law",
    "eight_law",
    "nine_law",
    "integer_law",
    "target_law",
    "later_law",
    "at_peak_law",
    "tail_law",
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
                     stdout=stream,stderr=subprocess.PIPE,timeout=670)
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
    require(len(pins)==5,'inherited files')
    for row in pins:
        h,src=row.split()
        require(digest(ROOT/src)==h,src)
    print('PASS pinned dependencies from Basket 76')
    inventory=(ROOT/'common/OneCorner.terms').read_text(encoding='utf8').splitlines()
    names=[k+'.'+s for k in CORE for s in PARTS[k]]
    require(inventory[1::2]==names and len(set(names))==39,'paired names')
    require(len(inventory)==78 and len(set(inventory[::2]))==39 and
        all(re.fullmatch(r'@@ \w+Law',s) for s in inventory[::2]),'inventory ids')
    for k,qty in [('Sweep',5),('BandCases',16),('DialSets',41),('OneCorner',3)]:
        spec=(ROOT/'common'/(k+'.defs')).read_text(encoding='utf8').split('@@ ')[1:]
        require(len(spec)==qty and len(set(x.split()[0] for x in spec))==qty,k)
        for lang in ['lean','rocq']:
            code=source(lang,k).read_text(encoding='utf8')
            for literal in spec:
                header,body=literal.strip().split('\n',1)
                if lang=='rocq':
                    header=header.replace('Nat','nat').replace('Bool','bool')
                    body=re.sub(r'tenPow (\d+)',r'tenPow \1%nat',body)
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
            else:require(ls==PARTS[k],(k,ls))
    print('PASS 39 paired theorem names. Review the interfaces and hypotheses separately.')

TESTS=[
    ('Shift the first seven-place tick by 10^-12','45882792291 ','45882792301 ','seven_table'),
    ('Move the final seven-place y by one unit','(-861713626)','(-861713627)','seven_table'),
    ('Move the first square toward the wrong side','8440434298 ','8440434299 ','seven_corner'),
    ('Move the eighth-place tick','125422460 ','125422450 ','eight_table'),
    ('Move the ninth-place tick','927840 ','927850 ','nine_table'),
    ('Reverse the alternating x perturbation','zx (center s)+u','zx (center s)-u','seven_rivals'),
    ('Reverse the alternating y perturbation','zy (center s)-u','zy (center s)+u','seven_rivals')
]

def perturb(d,lang):
    lean=lang=='lean'
    full=source(lang,'DialSets').read_text(encoding='utf8')
    head='theorem ' if lean else 'Theorem '
    header=full[:full.index(head+'seven_table')]
    suffix='\nend DialSets\n' if lean else '\n'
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
    (d/'Audit.lean').write_text('import OneCorner\n'+''.join('#print axioms '+k+'\n' for k in keys))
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
        print('PASS leanchecker and lean4lean for all 39 on the same export',h)
    if mutate:perturb(d,'lean')

def rocqcheck(d,mutate):
    print(run(d,'rocq','--version').strip())
    keys=[]
    for k in PARENT+CORE:
        src=source('rocq',k)
        shutil.copyfile(src,d/src.name)
        run(d,'rocq','c','-q',src.name)
        if k in CORE: keys.extend(k+'.'+x for x in PARTS[k])
    require(len(keys)==len(set(keys))==39,'Rocq inventory')
    (d/'Audit.v').write_text('Require Sweep BandCases DialSets OneCorner.\n'+''.join(
        'Goal True. Proof. idtac "CHECK '+k+'". exact I. Qed.\nPrint Assumptions '+k+'.\n' for k in keys))
    msg=run(d,'rocq','c','-q','Audit.v')
    reports=msg.split('CHECK ')[1:]
    require(len(reports)==len(keys),'reports')
    for key,r in zip(keys,reports):
        name,report=r.split('\n',1)
        require(name.strip()==key,name)
        print(key,report.strip())
        if 'Closed under the global context' in report:
            require(report.strip()=='Closed under the global context',key)
        else:
            allowed={'ClassicalDedekindReals.sig_forall_dec','FunctionalExtensionality.functional_extensionality_dep'}
            if key=='OneCorner.target_law':allowed={'ClassicalDedekindReals.sig_forall_dec'}
            require(not key.startswith('DialSets.'),key)
            require(set(re.findall(r'(?m)^([\w.]+)\s*:',report.split('Axioms:',1)[1]))==allowed,key)
    run(d,'rocqchk','-silent','OneCorner')
    print('PASS rocqchk on the real conclusion and its dependencies. Integer schedule checks closed.')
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
