"""Replay the two-row receipt theorem, importing the full width/tradeoff model."""
from verify import here,base,pins,need,run,sha,statements
import re,sys,shutil
from tempfile import TemporaryDirectory
from pathlib import Path

def shared():
    entries=[t.strip().split('\n',1) for t in (here/'Faces.terms').read_text().split('@@ ') if t.strip()]
    blocks=dict(entries)
    need(len(blocks)==len(entries)==18 and sum(k.endswith('Law') for k in blocks)==8,'inventory')
    for file,kind,stop in [('Faces.lean','def','\n\n'),('Faces.v','Definition','\n.\n')]:
        text=(here/file).read_text()
        for name,body in entries:
            head=re.search('(?m)^'+kind+' '+name+r' : [^\n]+ :=\n',text)
            need(head and text[head.end():].startswith(body+stop),name)
    print('PASS 18 common bodies and eight more law statements',sha(here/'Faces.terms'))
    return blocks

def perform(lang,bodies):
    lean=lang=='lean';ext='.lean'if lean else'.v'
    with TemporaryDirectory()as tmp:
        d=Path(tmp)
        def build(x,bad=False):
            args=['lean','-j2','-DwarningAsError=true','-o',x+'.olean']if lean else['rocq','c','-q']
            return run(d,*args,x+ext,bad=bad)
        names=[]
        for name in (['TwoReadings']if lean else[])+['RunNames','Retired','CompleteTable','Keep','Window','Faces']:
            f=(here if name in ('Window','Faces')else base/lang if name=='Keep'else base/lang/'pinned')/(name+ext)
            text=f.read_text()
            if name in ('Window','Faces'):
                need(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|native_decide|native_compute|parameters?|vm_cast_no_check)\b',text,re.I),'unexpected shortcut')
                names+=re.findall(r'(?m)^theorem (\w+)'if lean else r'(?m)^(?:Theorem|Lemma) (\w+)',text)
            else:need(sha(f)==pins[f.name],f)
            shutil.copyfile(f,d/f.name)
            print('Source',f.name,sha(f),flush=True)
            build(name)
        need(len(names)==len(set(names))==32,names)
        if lean:
            names=['QuietLine.'+x for x in names]
            (d/'Audit.lean').write_text('import Faces\n'+''.join('#print axioms '+x+'\n'for x in names))
            log=build('Audit')
            for name,line in zip(names,log.splitlines(),strict=True):
                m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
                need(m and m[1]==name and (not m[2] or set(m[2].split(', '))<={'propext','Classical.choice','Quot.sound'}),line)
                print(line)
            if '--dual'in sys.argv:
                target=d/'terms.ndjson'
                with target.open('xb')as out:run(d,'leanexport','Audit','--',*names,out=out)
                h=sha(target)
                need('Lean default kernel accepts'in run(d,'leanchecker','--from-export',str(target)),'kernel')
                info=run(d,'lean4lean','-v','--import',str(target))
                actual={s.split('adding thmDecl ',1)[1].split()[0] for s in info.splitlines() if 'adding thmDecl 'in s}
                need(set(names)<=actual and sha(target)==h,'coverage')
                print('PASS leanchecker and lean4lean on the same export',h)
        else:
            (d/'Audit.v').write_text('Require Import Window Faces.\n'+''.join('Print Assumptions '+x+'.\n'for x in names))
            log=build('Audit')
            need(log.count('Closed under the global context')==len(names)and 'Axioms:'not in log,log[:620])
            run(d,'rocqchk','-silent','Faces')
            print('PASS rocqchk and closed results',*names)
        if '--mutate'in sys.argv:
            for title,x,y,law in [('FaceLaw','gap n x y','gap n y x','face_law'),
                ('GuardLaw','PairAt n l s r','PairAt n l s zero','guard_law'),
                ('SharpLaw','TogetherRows firstTwo) zero','TogetherRows firstTwo) one','sharp_law'),
                ('ReceiptLaw','upper n l s','lower n l s','receipt_law')]:
                phrase=bodies[title]
                need(text.count(phrase)==phrase.count(x)==1,title)
                (d/('Wrong'+ext)).write_text(text.replace(phrase,phrase.replace(x,y)))
                err=build('Wrong',True)
                pos=int(re.search(r'Wrong\.lean:(\d+):'if lean else r'Wrong\.v", line (\d+),',err)[1])
                seen=[s.split()[1] for s in text.splitlines()[:pos]if s.startswith(('theorem ','Theorem ','Lemma '))]
                need(seen and seen[-1]==law,(title,err[:250]))
                print('REJECT',ext,title,'in',law,'line',pos,flush=True)
        print('PASS',lang,len(names),'named results including Window')
if __name__=='__main__':
    statements()
    data=shared()
    if '--rocq-only'not in sys.argv:perform('lean',data)
    if '--lean-only'not in sys.argv:perform('rocq',data)
