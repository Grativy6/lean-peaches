"""Close the B12–B13 interface. Keep the exact budget distinct from publication costs."""
from verify_six import root,source,pins,units,compile_one,statement_check,run,need,digest,emit
from pathlib import Path
import re,sys,shutil,tempfile
second=source.parent/'show-an-example'
extraPins={'ShowAnother.lean':'3f50b87f3660ddead2ef7b07f84f26478079ca56317e2ff9e5f77b8978a782f6',
           'ShowAnother.v':'72d21c31b56584706bf1d01cecdbd3a62c7a5632a2bafaf344c25d67ed5b6131'}
def shared():
    statements=[block.strip().split('\n',1)for block in (root/'Bridge.terms').read_text().split('@@ ')if block.strip()]
    need([a for a,b in statements]==['CountLaw','PublicLaw','PrivateLaw','ReleaseLaw'],'contract names')
    for lang in ('lean','v'):
        src=(root/('Bridge.'+lang)).read_text()
        for title,body in statements:
            chunk=('def 'if lang=='lean'else'Definition ')+title+' : Prop :=\n'+body+('\n\n'if lang=='lean'else'\n.\n')
            need(src.count(chunk)==1,title)
    emit('PASS four bridge statements',digest(root/'Bridge.terms'))
def replay(lean):
    lang='lean' if lean else 'rocq'
    ext='.lean' if lean else '.v'
    specs=[('RunNames',source/lang/'pinned'),('Printer',source/lang/'pinned'),
        ('Overlap',source/lang/'pinned'),('ThirdChoice',source/lang),('ShowAnother',second/lang)]
    if lean:specs.insert(0,('TwoReadings',source/lang/'pinned'))
    with tempfile.TemporaryDirectory()as tmp:
        d=Path(tmp)
        names=[]
        for name,folder in specs+[(n,root)for n in units+['Example','Bridge']]:
            f=folder/(name+ext)
            if folder!=root:
                need(digest(f)=={**pins,**extraPins}[f.name],f.name)
                if name in ('RunNames','TwoReadings'):need(digest(second/lang/'pinned'/f.name)==digest(f),'pin disagreement')
            else:
                src=f.read_text()
                need(not re.search(r'\b(sorry|admit|admitted|axioms?|native_decide|native_compute|unsafe|abort|parameters?|vm_cast_no_check)\b',src,re.I),name)
                names.extend(re.findall(r'(?m)^theorem (\w+)' if lean else r'(?m)^(?:Theorem|Lemma) (\w+)',src))
            shutil.copyfile(f,d/f.name)
            compile_one(d,lean,name)
            emit('Source',f.name,digest(f))
        need(len(names)==len(set(names))==(51 if lean else 44),names)
        if lean:
            names=['SixQuestions.'+n for n in names]
            (d/'Audit.lean').write_text('import Bridge\n'+''.join('#print axioms '+n+'\n'for n in names))
            lines=compile_one(d,True,'Audit').splitlines()
            for name,line in zip(names,lines,strict=True):
                m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
                need(m and m[1]==name and (not m[2] or set(m[2].split(', '))<={'propext','Classical.choice','Quot.sound'}),line)
                emit(line)
            if '--dual'in sys.argv:
                terms=d/'terms.ndjson'
                with terms.open('xb')as f:run(d,'leanexport','Audit','--',*names,stdout=f)
                h=digest(terms)
                need('Lean default kernel accepts'in run(d,'leanchecker','--from-export',str(terms)),'leanchecker')
                log=run(d,'lean4lean','-v','--import',str(terms))
                actual={x.split('adding thmDecl ',1)[1].split()[0]for x in log.splitlines()if 'adding thmDecl ' in x}
                need(set(names)<=actual and h==digest(terms),'same-export coverage')
                emit('PASS leanchecker and lean4lean on the same export',h)
        else:
            (d/'Audit.v').write_text('Require Import Grouping Bottleneck Cases Six Example Bridge.\n'+''.join(
                'Print Assumptions '+n+'.\n'for n in names))
            report=compile_one(d,False,'Audit')
            need(report.count('Closed under the global context')==len(names)and 'Axioms:' not in report,report[:550])
            run(d,'rocqchk','-silent','Bridge')
            emit('PASS rocqchk and closed assumptions',*names)
        if '--mutate' in sys.argv:
            text=(root/('Bridge'+ext)).read_text()
            for left,right in [('leN six b','leN five b'),('deny (announced b two)','deny (privateChoice b two)')]:
                need(text.count(left)==1,left)
                (d/('Altered'+ext)).write_text(text.replace(left,right))
                msg=compile_one(d,lean,'Altered',True)
                line=text[:text.index(('theorem 'if lean else'Theorem ')+'releaseLaw')].count('\n')+(1 if lean else 2)
                loc=f'Altered.lean:{line}:'if lean else f'Altered.v", line {line},'
                need(loc in msg and ('mismatch' in msg.lower() if lean else 'type' in msg.lower()),msg[:620])
                emit('REJECT changed promise',left,'to',right,'in releaseLaw at',line)
        emit('PASS',lang,len(names),'results, inclusive of six-question proof')
if __name__=='__main__':
    statement_check();shared()
    if '--rocq-only'not in sys.argv:replay(True)
    if '--lean-only'not in sys.argv:replay(False)
