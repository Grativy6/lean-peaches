"""Replay all modules, including the general orientation test. Reuse the earlier input pins and controls."""
from proofs import here,bench,desk,pins,run,need,sha,previous,bridge,prior,calendar,variants as baseChecks,study as earlier,resolve
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil,sys
study=earlier+['Alignment']
variants=baseChecks+[
 ('Alignment','ConstraintLaw','consistentEdges f v','consistentEdges f empty','constraint_law'),
 ('Alignment','BlindLaw','common reserve reserve fortyTwo f','aware reserve reserve fortyTwo f','blind_law')]
def statements():
    bodies={}
    for stem in study:
        blocks=[q.strip().split('\n',1) for q in (here/(stem+'.terms')).read_text().split('@@ ') if q.strip()]
        for file,head,end in [(stem+'.lean','def','\n\n'),(stem+'.v','Definition','\n.\n')]:
            text=(here/file).read_text()
            for n,body in blocks:
                match=re.search('(?m)^'+head+' '+n+r' : ([^\n]+) :=\n',text)
                need(match and text[match.end():].startswith(body+end),n)
        print('PASS shared bodies',len(blocks),stem,sha(here/(stem+'.terms')),flush=True)
        for n,body in blocks:
            need(n not in bodies,n)
            bodies[n]=body
    need(len(bodies)==69 and sum(k.endswith('Law')for k in bodies)==41,'statements')
    return bodies
def verify(lang,bodies):
    lean=lang=='lean';ext='.lean'if lean else '.v'
    with TemporaryDirectory()as folder:
        d=Path(folder)
        def build(stem,fail=False):
            if lean:return run(d,'lean','-j1','-DwarningAsError=true','-o',stem+'.olean',stem+ext,bad=fail)
            return run(d,'rocq','c','-q',stem+ext,bad=fail)
        print(run(d,'lean'if lean else'rocq','--version').strip())
        deps=(['TwoReadings']if lean else[])+['RunNames','Retired','CompleteTable','Keep','Roof','Window','Faces']+previous+['LineItems','Shortest']+bridge+prior+calendar
        names=[];qualified=[]
        for stem in deps+study:
            file=(here if stem in study else resolve(stem,lang))/(stem+ext)
            if stem in deps:
                need(sha(file)==pins[file.name],'pin drift '+file.name)
                if stem in ('RunNames','LineItems'):
                    for folder in (['which-quote','no-shorter-list'] if stem=='RunNames'else['no-shorter-list']):
                        need(sha(file)==sha(desk/folder/lang/'pinned'/file.name),'shared source drift')
            elif stem in study:
                code=file.read_text()
                need(not re.search(r'\b(admitted|sorry|admit|axioms?|unsafe|native_decide|native_compute|parameters?|vm_cast_no_check)\b',code,re.I),'unexpected shortcut')
                found=re.findall(r'(?m)^theorem (\w+)'if lean else r'(?m)^(?:Lemma|Theorem) (\w+)',code)
                names+=found
                qualified += [stem+'.'+x for x in found]
            print('Source',file.name,sha(file),flush=True)
            shutil.copyfile(file,d/file.name)
            build(stem)
        need(len(set(names))==len(names)==71,names)
        need(sum(x.endswith('_law') for x in names)==41,names)
        if lean:
            names=['Switch.'+s for s in names]
            (d/'Audit.lean').write_text('import Alignment\nimport Double\n'+''.join('#print axioms '+s+'\n'for s in names))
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
            (d/'Audit.v').write_text('Require Switch TwoStates ThirtyOne Sight Mirror Links ModePairs Double Alignment.\n'+''.join('Print Assumptions '+s+'.\n'for s in qualified))
            report=build('Audit')
            need(report.count('Closed under the global context')==len(names) and 'Axioms:'not in report,report[:500])
            run(d,'rocqchk','-silent','Alignment','Double')
            print('PASS rocqchk and closed assumptions',*names,flush=True)
        if '--mutate'in sys.argv:
            for stem,title,old,new,target in variants:
                code=(d/(stem+ext)).read_text()
                block=bodies[title]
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
    b=statements()
    if '--rocq-only'not in sys.argv:verify('lean',b)
    if '--lean-only'not in sys.argv:verify('rocq',b)
