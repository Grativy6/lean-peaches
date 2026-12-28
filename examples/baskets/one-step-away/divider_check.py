"""Check the two-parcel control against its original imports."""
from verify import base,desk,here,sha,need,pins,run
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil,re,sys
def check(lean):
    blocks=[t.strip().split('\n',1) for t in (here/'Divider.terms').read_text().split('@@ ')if t.strip()]
    need(len(dict(blocks))==len(blocks)==7,'inventory')
    ext='.lean'if lean else'.v'
    lang='lean'if lean else'rocq'
    with TemporaryDirectory()as temp:
        d=Path(temp)
        def build(stem,fail=False):
            if lean:return run(d,'lean','-j1','-DwarningAsError=true','-o',stem+'.olean',stem+ext,bad=fail)
            return run(d,'rocq','c','-q',stem+ext,bad=fail)
        deps=(['TwoReadings']if lean else[])+['RunNames','Retired','CompleteTable','Keep','Roof','Window','Faces']
        for stem in deps+['Radius','Count','Seven','Courier','Divider']:
            src=here if stem not in deps else desk/'quiet-line' if stem in ('Window','Faces') else base/lang if stem=='Roof'else base/lang/'pinned'
            file=src/(stem+ext)
            if stem in deps:need(sha(file)==pins[file.name],file)
            shutil.copyfile(file,d/file.name)
            print('Source',file.name,sha(file),flush=True)
            build(stem)
        code=file.read_text()
        head,end=('def','\n\n')if lean else ('Definition','\n.\n')
        for n,body in blocks:
            match=re.search('(?m)^'+head+' '+n+r' : [^\n]+ :=\n',code)
            need(match and code[match.end():].startswith(body+end),n)
        print('PASS Divider 7 common bodies, 4 laws',sha(here/'Divider.terms'))
        need(not re.search(r'\b(admitted|sorry|admit|axioms?|unsafe|native_decide|native_compute|parameters?|vm_cast_no_check)\b',code,re.I),'unexpected shortcut')
        names=re.findall(r'(?m)^theorem (\w+)'if lean else r'(?m)^(?:Lemma|Theorem) (\w+)',code)
        need(names==['divider_law','two_safe','cut_law','shift_law','answer_law'],names)
        if lean:
            names=['OneStep.'+s for s in names]
            (d/'Audit.lean').write_text('import Divider\n'+''.join('#print axioms '+s+'\n'for s in names))
            report=build('Audit').splitlines()
            for name,line in zip(names,report,strict=True):
                m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
                need(m and m[1]==name and (not m[2] or set(m[2].split(', '))<={'propext','Classical.choice','Quot.sound'}),line)
                print(line)
            if '--dual'in sys.argv:
                data=d/'export.ndjson'
                with data.open('xb')as out:run(d,'leanexport','Audit','--',*names,out=out)
                h=sha(data)
                need('Lean default kernel accepts'in run(d,'leanchecker','--from-export',str(data)),'Lean kernel failed')
                logs=run(d,'lean4lean','-v','--import',str(data))
                covered={s.split('adding thmDecl ',1)[1].split()[0] for s in logs.splitlines()if 'adding thmDecl 'in s}
                need(set(names)<=covered and h==sha(data),'export coverage')
                print('PASS leanchecker and lean4lean on same export',h,flush=True)
        else:
            (d/'Audit.v').write_text('Require Import Radius Count Seven Courier Divider.\n'+''.join('Print Assumptions '+s+'.\n'for s in names))
            report=build('Audit')
            need(report.count('Closed under the global context')==len(names) and 'Axioms:'not in report,report[:500])
            run(d,'rocqchk','-silent','Divider')
            print('PASS rocqchk and closed assumptions',*names,flush=True)
        if '--mutate'in sys.argv:
            for stem,title,old,new,target in [('Divider','CutLaw','size r) fifteen','size r) (successor fifteen)','cut_law'),
                    ('Divider','ShiftLaw','threeOn) three','threeOn) two','shift_law')]:
                code=(d/(stem+ext)).read_text()
                block=dict(blocks)[title]
                need(code.count(block)==block.count(old)==1,title)
                alt=code.replace(block,block.replace(old,new))
                (d/('Bad'+ext)).write_text(alt)
                msg=build('Bad',True)
                loc=int(re.search(r'Bad\.lean:(\d+):'if lean else r'Bad\.v", line (\d+),',msg)[1])
                before=alt.splitlines()[:loc]
                where=[s.split()[1]for s in before if s.startswith(('theorem ','Lemma ','Theorem '))]
                need(where and where[-1]==target,(target,loc,msg[:460]))
                print('REJECT',ext,title,old,'->',new,'in proof',target,'line',loc,flush=True)
        print('PASS',lang,len(names),'named declarations')
if __name__=='__main__':
    check(True)
    check(False)
