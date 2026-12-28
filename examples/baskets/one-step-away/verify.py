"""Offline replay of the distance, counting, loss and distinct-row claims."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys,os,re,subprocess,shutil,hashlib
here=Path(__file__).resolve().parent
desk=here.parent
base=desk/'below-the-roof'
pins={
 'Keep.lean':'4ac0a2cd84193addc7f1092a7a778e3617c9ed86f309b01fb2a1a7f6239af77c',
 'CompleteTable.lean':'cf5a54fbbcbf746d53a5aa19848d63e59dbc552908335c44b17bd158a3a3fd7b',
 'Retired.lean':'e2379911b227396b31e14ce6d3e67b713bae058ec3258a0ab9983167349a807a',
 'RunNames.lean':'2aeaa77897aa11253b45479a15c710ae7315557c55d41d07004353a3393c7aea',
 'TwoReadings.lean':'84e5ba93c78301e44e8d2221fc2949920d8da2375e0db2437b73e9419d6af32d',
 'Keep.v':'ff4eefd7efa0c4193d3deda4d0301a0c6fa7879c24ab1baac91957691f29825b',
 'CompleteTable.v':'9aba0451ebc49cb0998ce25e0902552b4099728b29e82bce8685f8a511713e30',
 'Retired.v':'caba896e08fc18ef133caa2c90bb1157f9618ace821116c919bf54a43a242ae7',
 'RunNames.v':'8a985693ad71d136aec812e5320998d0c99aa0b88122e7f1f2e95c231d05cbb2'}
pins.update({
 'Roof.lean':'fe59185c5f5015ecfb70c7388c860871cb5f4302e0762db51918fa88b840d38e',
 'Roof.v':'d3694c06c864712a7e659b7a9a82d4dba632cae009c4ea42e5a6b0c1c27c1aad',
 'Faces.lean':'e76cf7c15c6a609ed2481c4035404808b561e6e7f28ab37114b2ad9782ade587',
 'Faces.v':'394664cdc58b2025d627e512bb9ddbaf2b08c6eb6922b3b852cb74bf9e519957',
 'Window.lean':'792b8dda74e840749c1ec33dbb4d789a9f0ebfa44bf9fc73d19d95af488b8ffd',
 'Window.v':'da81c1571a8850e184851e3895eee37f2666e89e1e26b9f21bdd71d7b05acdd3'})
variants=[
 ('Radius','DistanceLaw','eqN (Dist n x s)','eqN (Dist n x x)','distance_law'),
 ('Count','BallLaw','successor n','n','ball_law'),
 ('Seven','SevenLaw','leN fifteen m','leN (successor fifteen) m','seven_law'),
 ('Courier','CopyLaw','times fifteen (successor d)','times fifteen d','copy_law'),
 ('Spare','OneLossLaw','addN fifteen sixteen','addN fifteen fifteen','one_loss_law')]
modules=['Radius','Count','Seven','Courier','Spare']
def need(ok,x):
    if not ok:raise ValueError(x)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(d,*args,bad=False,out=subprocess.PIPE):
    r=subprocess.run(args,cwd=d,env=dict(os.environ,LEAN_PATH=str(d)),timeout=1100,
        stdout=out,stderr=subprocess.PIPE)
    s=((r.stdout or b'')+r.stderr).decode(errors='replace')
    if bad:need(r.returncode>0 and re.search(r'error[:( ]',s,re.I),(args,s[:800]))
    else:need(not r.returncode and not re.search(r'warning[: (]|sorryAx|admitted',s,re.I),(args,s[-900:]))
    return s
def statements():
    bodies={}
    for stem in modules:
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
    need(len(bodies)==32 and sum(k.endswith('Law')for k in bodies)==22,'statements')
    return bodies
def verify(lang,bodies):
    lean=lang=='lean';ext='.lean'if lean else '.v'
    with TemporaryDirectory()as folder:
        d=Path(folder)
        def build(stem,fail=False):
            if lean:return run(d,'lean','-j1','-DwarningAsError=true','-o',stem+'.olean',stem+ext,bad=fail)
            return run(d,'rocq','c','-q',stem+ext,bad=fail)
        print(run(d,'lean'if lean else'rocq','--version').strip())
        deps=(['TwoReadings']if lean else[])+['RunNames','Retired','CompleteTable','Keep','Roof','Window','Faces']
        names=[]
        for stem in deps+modules:
            src=here if stem in modules else desk/'quiet-line' if stem in ('Window','Faces') else base/lang if stem=='Roof'else base/lang/'pinned'
            file=src/(stem+ext)
            if stem in deps:need(sha(file)==pins[file.name],'pin drift '+file.name)
            else:
                code=file.read_text()
                need(not re.search(r'\b(admitted|sorry|admit|axioms?|unsafe|native_decide|native_compute|parameters?|vm_cast_no_check)\b',code,re.I),'unexpected shortcut')
                names+=re.findall(r'(?m)^theorem (\w+)'if lean else r'(?m)^(?:Lemma|Theorem) (\w+)',code)
            print('Source',file.name,sha(file),flush=True)
            shutil.copyfile(file,d/file.name)
            build(stem)
        need(len(set(names))==len(names)==(57 if lean else 58),names)
        need(sum(x.endswith('_law') for x in names)==22,names)
        if lean:
            names=['OneStep.'+s for s in names]
            (d/'Audit.lean').write_text('import Spare\n'+''.join('#print axioms '+s+'\n'for s in names))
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
            (d/'Audit.v').write_text('Require Import Radius Count Seven Courier Spare.\n'+''.join('Print Assumptions '+s+'.\n'for s in names))
            report=build('Audit')
            need(report.count('Closed under the global context')==len(names) and 'Axioms:'not in report,report[:500])
            run(d,'rocqchk','-silent','Spare')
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
    if '--rocq-only' not in sys.argv:verify('lean',b)
    if '--lean-only' not in sys.argv:verify('rocq',b)
