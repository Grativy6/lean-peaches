"""Replay both proofs of the consequences of the fixed graph. No catalog extraction here."""
import os,sys,re,subprocess,tempfile,shutil
from pathlib import Path
from hashlib import sha256
base=Path(__file__).resolve().parent
def need(ok,what):
    if not ok:raise ValueError(what)
def digest(f):return sha256(f.read_bytes()).hexdigest()
def run(d,*cmd,bad=False,out=subprocess.PIPE):
    p=subprocess.run(cmd,cwd=d,env=dict(os.environ,LEAN_PATH=str(d)),
        stdout=out,stderr=subprocess.PIPE,timeout=200)
    s=((p.stdout or b'')+p.stderr).decode('utf8',errors='replace')
    need((p.returncode==0 if not bad else p.returncode>0),(cmd,s[-1300:]))
    return s
def contracts():
    bodies=[x.strip().split('\n',1)for x in (base/'Promises.terms').read_text().split('@@ ') if x.strip()]
    need(len(bodies)==5,'law count')
    for lean in (True,False):
        text=(base/('Promise.lean' if lean else 'Promise.v')).read_text()
        for name,body in bodies:
            block=('def ' if lean else 'Definition ')+name+' : Prop :=\n'+body+('\n\n'if lean else '\n.\n')
            need(text.count(block)==1,name)
    print('PASS five shared statements',digest(base/'Promises.terms'))
def verify(lean):
    suffix='.lean' if lean else '.v'
    with tempfile.TemporaryDirectory()as folder:
        d=Path(folder)
        def compile_unit(name,bad=False):
            argv=['lean','-j2','-DwarningAsError=true','-o',name+'.olean']if lean else ['rocq','c','-q']
            return run(d,*argv,name+suffix,bad=bad)
        names=[]
        for stem in ('HeaderData','Keep','Promise'):
            f=d/(stem+suffix)
            shutil.copyfile(base/f.name,f)
            print('Source',f.name,digest(f),flush=True)
            text=f.read_text(encoding='utf8')
            need(not re.search(r'\b(?:sorry|admit|admitted|axioms?|native_decide|native_compute|unsafe|abort|parameter)\b',text,re.I),'unexpected proof shortcut')
            compile_unit(stem)
            pat=r'(?m)^theorem (\w+)' if lean else r'(?m)^(?:Theorem|Lemma) (\w+)'
            names+=re.findall(pat,text)
        need(len(names)==len(set(names))==(21 if lean else 19),names)
        audit=d/('Audit'+suffix)
        if lean:
            names=['Kept.'+n for n in names]
            audit.write_text('import Promise\n'+''.join('#print axioms '+n+'\n'for n in names))
            lines=compile_unit('Audit').splitlines()
            for name,line in zip(names,lines,strict=True):
                m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
                need(m and m[1]==name and (not m[2] or set(m[2].split(', '))<=
                    {'propext','Classical.choice','Quot.sound'}),line)
                print(line)
            if '--dual' in sys.argv:
                terms=d/'terms.ndjson'
                with terms.open('xb')as f:run(d,'leanexport','Audit','--',*names,out=f)
                h=digest(terms)
                need('Lean default kernel accepts'in run(d,'leanchecker','--from-export',str(terms)),'Lean kernel')
                data=run(d,'lean4lean','-v','--import',str(terms))
                covered={s.split('adding thmDecl ',1)[1].split()[0]for s in data.splitlines()if 'adding thmDecl ' in s}
                need(set(names)<=covered and h==digest(terms),'same export and coverage')
                print('PASS leanchecker and lean4lean on one export',h,flush=True)
        else:
            audit.write_text('Require Import Keep Promise.\n'+''.join('Print Assumptions '+n+'.\n'for n in names))
            report=compile_unit('Audit')
            need(report.count('Closed under the global context')==len(names)and 'Axioms:' not in report,report[:500])
            run(d,'rocqchk','-silent','Promise')
            print('PASS rocqchk and closed assumptions',*names)
        if '--mutate' in sys.argv:
            src=(d/('Promise'+suffix)).read_text()
            for a,b,target in [('eqN e eight','eqN e eighteen','lockLaw'),('leN eighteen k','leN thirtyFour k','fullLaw'),('within widthFour','within widthTwo','bitLaw')]:
                need(src.count(a)==1,'mutation input')
                copy=src.replace(a,b)
                f=d/('Counter'+suffix)
                f.write_text(copy)
                line=1+copy[:copy.index(('theorem 'if lean else 'Theorem ')+target)].count('\n')
                # Each Rocq proof is on the line following its theorem.
                fail=compile_unit('Counter',bad=True)
                loc=(f'Counter.lean:{line}:' if lean else f'Counter.v", line {line+1},')
                need(loc in fail and ('mismatch' in fail.lower() if lean else 'type' in fail.lower()),(loc,fail[:450]))
                print('REJECT',suffix,a,'to',b,'in proof',target,'at',loc)
        print('PASS',len(names),'named results',suffix,flush=True)

if __name__=='__main__':
    contracts()
    for lean in [True,False]:verify(lean)
