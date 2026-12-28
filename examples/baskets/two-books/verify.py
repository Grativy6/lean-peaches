"""Check the two plans against the pinned obstruction, and verify every shared-name row."""
from pathlib import Path
import os,sys,re,subprocess,tempfile,shutil
base=Path(__file__).resolve().parent
parent=base.parent/'comparisons'
sys.path.insert(0,str(parent))
from prove import run,digest,need
pinned={
  'Keep.lean':'14c2129bbce0d89b04d008759731f1011340088a114774c0064adc46eece1398',
  'Keep.v':'b1c6fcd459c4890ae12de0c8f87fe89691c80e24a155f240026c4c69fb8843c8',
  'HeaderData.lean':'8f64b93d1acf600b6b0215d1029349d12ad5767f5c93b750075889934ef19e9d',
  'HeaderData.v':'8b4b1c50321aeca34fe6815721deecd432f388fc15e7c656c2c87105a083913e'}
def contracts():
    bodies=[x.strip().split('\n',1)for x in (base/'Reading.terms').read_text().split('@@ ') if x.strip()]
    need(len(bodies)==6,'law count')
    for lean in (True,False):
        text=(base/('Reading.lean' if lean else 'Reading.v')).read_text()
        for name,body in bodies:
            block=('def ' if lean else 'Definition ')+name+' : Prop :=\n'+body+('\n\n'if lean else '\n.\n')
            need(text.count(block)==1,name)
    print('PASS six shared statements',digest(base/'Reading.terms'))
def verify(lean):
    suffix='.lean' if lean else '.v'
    with tempfile.TemporaryDirectory()as folder:
        d=Path(folder)
        def compile_unit(name,bad=False):
            argv=['lean','-j2','-DwarningAsError=true','-o',name+'.olean']if lean else ['rocq','c','-q']
            return run(d,*argv,name+suffix,bad=bad)
        names=[]
        for stem in ('HeaderData','Keep','BookData','TwoBooks','IndexData','Directory','Reading'):
            f=d/(stem+suffix)
            shutil.copyfile((parent if f.name in pinned else base)/f.name,f)
            if f.name in pinned:need(digest(f)==pinned[f.name],'changed import '+f.name)
            print('Source',f.name,digest(f),flush=True)
            text=f.read_text(encoding='utf8')
            need(not re.search(r'\b(?:sorry|admit|admitted|axioms?|native_decide|native_compute|unsafe|abort|parameter)\b',text,re.I),'unexpected proof shortcut')
            compile_unit(stem)
            pat=r'(?m)^theorem (\w+)' if lean else r'(?m)^(?:Theorem|Lemma) (\w+)'
            names+=re.findall(pat,text)
        need(len(names)==len(set(names))==(46 if lean else 45),names)
        audit=d/('Audit'+suffix)
        if lean:
            names=['Kept.'+n for n in names]
            audit.write_text('import Reading\n'+''.join('#print axioms '+n+'\n'for n in names))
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
            audit.write_text('Require Import Keep TwoBooks Directory Reading.\n'+''.join('Print Assumptions '+n+'.\n'for n in names))
            report=compile_unit('Audit')
            need(report.count('Closed under the global context')==len(names)and 'Axioms:' not in report,report[:500])
            run(d,'rocqchk','-silent','Reading')
            print('PASS rocqchk and closed assumptions',*names)
        if '--mutate' in sys.argv:
            src=(d/('Reading'+suffix)).read_text()
            for a,b,target in [('Dispute catalog a b zero two','Dispute catalog a b zero four','forcedLaw'),('PriceHit a thirtyFour','PriceHit a eight','ownersLaw'),('member i seven','member i six','sevenLaw'),('Carries four','Carries eight','threeBitsLaw')]:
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
