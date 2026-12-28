"""Offline replay of the interval, stamp, quote and grant bridges."""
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
pins.update({
 "Radius.lean": "1d4c1543b751261228ea0a6e8f8b36c1c3ac4cdd5d3e843318dbdbb87c92e08b",
 "Count.lean": "a2cd0b2c789920a824bba20feeb20900cca313ee9a93761ac8ba539c73c0401c",
 "Seven.lean": "2ad7abe939aa5529f60a6811a029629e9aaa8c1dd9538edb514d1ccd0d1a3e9e",
 "Courier.lean": "7ccf6f7a045c1c3830440c72e671fa024d07ed84798c99c6dbe154ea487c6453",
 "Divider.lean": "eec1c231abccc7c511ff353f366ada76a21c930dc0bc859915df439f54cb1c23",
 "Seal.lean": "e2b2cc88b9c39ddcc7ebdde141beb1f52f3208b483122fdc6d4394f8fe8e6c10",
 "Radius.v": "ef49b4e5998383859e063abb56dadcd166fae53bab3c425bd06bb9afc5610ff8",
 "Count.v": "23d1f279f63e0ca32f9e9f61bd53551f9692304fcc4eb7a10fe5ebcb16fc24db",
 "Seven.v": "0d1760c49705c05ab4f8d29936ed1c0338c53d67c110f0ee9c667b233a23ed98",
 "Courier.v": "1776e003687bbb2383b3b9fa1358e607abfe045c05fb53923280d7ee9ebb0f89",
 "Divider.v": "8634304a0751370dfd414f0bddee5fca67b66569fb0661dd23b2a4bb5dcadeee",
 "Seal.v": "3358f67fb47a486ea22f8a7ed066ca08c96064dcb7c760363c92a6945df6477c",
 "LineItems.lean": "0a109b74bb7ca217ab6baba10a50149028c321ee3d703f303484fa6876f22b40",
 "Shortest.lean": "71aeb041c3eaa8b99c01680c173f82c4c5219f9abf7a847a35f844fae59c737f",
 "LineItems.v": "929f4654c1d2df134a799dcca7acfd46de45fc8b8c713a2572e5d6f81227776c",
 "Shortest.v": "7c50f135c011c655cb4f8b1424b911b1a856db4777ba1c061348e5eb1a424811"
})
variants=[
 ('Interval','SpaceLaw','Band (width xs) a b k','Band (width xs) b a k','space_law'),
 ('Interval','IntervalLaw','plusC hi b','plusC lo b','interval_law'),
 ('Position','TagLaw','MustSplit m a b tag','MustSplit m b a tag','tag_law'),
 ('Position','StampLaw','Spaces m a b','minusC (Spaces m a b) one','stamp_law'),
 ('Quotes','TriangleLaw','three two triangle','three one triangle','triangle_law'),
 ('Quotes','MistakeLaw','brief brief three two','brief brief three three','mistake_law'),
 ('Routing','BlindLaw','canPair welded plate five two','canPair welded plate five three','blind_law'),
 ('Grants','BreakLaw','(successor thirty) two','thirty two','break_law')]
modules=['Interval','Position','Quotes','Routing','Grants']
previous=['Radius','Count','Seven','Courier','Divider','Seal']
def src(stem,lang):
    if stem in modules:return here
    if stem in previous:return desk/'one-step-away'
    if stem in ('Window','Faces'):return desk/'quiet-line'
    if stem=='LineItems':return desk/'which-quote'/lang
    if stem=='Shortest':return desk/'no-shorter-list'/lang
    return base/lang if stem=='Roof'else base/lang/'pinned'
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
    need(len(bodies)==36 and sum(k.endswith('Law')for k in bodies)==27,'statements')
    return bodies
def verify(lang,bodies):
    lean=lang=='lean';ext='.lean'if lean else '.v'
    with TemporaryDirectory()as folder:
        d=Path(folder)
        def build(stem,fail=False):
            if lean:return run(d,'lean','-j1','-DwarningAsError=true','-o',stem+'.olean',stem+ext,bad=fail)
            return run(d,'rocq','c','-q',stem+ext,bad=fail)
        print(run(d,'lean'if lean else'rocq','--version').strip())
        deps=(['TwoReadings']if lean else[])+['RunNames','Retired','CompleteTable','Keep','Roof','Window','Faces']+previous+['LineItems','Shortest']
        names=[]
        for stem in deps+modules:
            file=src(stem,lang)/(stem+ext)
            if stem in deps:
                need(sha(file)==pins[file.name],'pin drift '+file.name)
                if stem in ('RunNames','LineItems'):
                    for folder in (['which-quote','no-shorter-list'] if stem=='RunNames'else['no-shorter-list']):
                        need(sha(file)==sha(desk/folder/lang/'pinned'/file.name),'shared source drift')
            else:
                code=file.read_text()
                need(not re.search(r'\b(admitted|sorry|admit|axioms?|unsafe|native_decide|native_compute|parameters?|vm_cast_no_check)\b',code,re.I),'unexpected shortcut')
                names+=re.findall(r'(?m)^theorem (\w+)'if lean else r'(?m)^(?:Lemma|Theorem) (\w+)',code)
            print('Source',file.name,sha(file),flush=True)
            shutil.copyfile(file,d/file.name)
            build(stem)
        need(len(set(names))==len(names)==(37 if lean else 39),names)
        need(sum(x.endswith('_law') for x in names)==27,names)
        if lean:
            names=['Parcel.'+s for s in names]
            (d/'Audit.lean').write_text('import Routing\nimport Grants\n'+''.join('#print axioms '+s+'\n'for s in names))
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
            (d/'Audit.v').write_text('Require Import Interval Position Quotes Routing Grants.\n'+''.join('Print Assumptions '+s+'.\n'for s in names))
            report=build('Audit')
            need(report.count('Closed under the global context')==len(names) and 'Axioms:'not in report,report[:500])
            run(d,'rocqchk','-silent','Grants','Routing')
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
