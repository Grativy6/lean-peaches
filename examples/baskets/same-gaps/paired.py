"""Audit the four-site criterion and the smallest failure of inspection by fours."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil,sys,os,subprocess,hashlib
here=Path(__file__).resolve().parent
desk=here.parent
bend=desk/'one-bend'
sun=desk/'sunflower-gaps'
if not __debug__:raise SystemExit('Keep Python checks enabled.')
def need(ok,x):
    if not ok:raise ValueError(x)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(d,*args,bad=False,out=subprocess.PIPE):
    p=subprocess.run(args,cwd=d,env=dict(os.environ,LEAN_PATH=str(d)),stdout=out,stderr=subprocess.PIPE,timeout=1200)
    msg=((p.stdout or b'')+p.stderr).decode(errors='replace')
    need(p.returncode>0 if bad else p.returncode==0,(args,msg[-1600:]))
    if bad:need(not re.search(r'(timeout|time limit|memory exhausted|stack overflow|unknown (?:identifier|constant)|not found|syntax error|heartbeats|interrupted)',msg,re.I),msg[:900])
    return msg

pins={
  "SunflowerGaps.lean": "f6815711542bcc37e127055a1495ec8a0d48f036380b955f2f369e3125487f78",
  "SunflowerGaps.v": "3f674d9ccea206f794067c856771413b9cb3ec4caba978bcd0f815fa8c5f6a0d",
  "OneBend.lean": "69131b1d9128b20a41e77c8667fdf914de3b85dbaa4f1d2bfe80a15fd741045a",
  "OneBend.v": "00296b65868861c5199c04d0154a4869375572f1654829873bb82ff1738d9c10"
}
def resolve(stem,lang):return (sun if stem=='SunflowerGaps'else bend)/lang
study=["Frames","Shelter","ThreeOnOne","Threshold","TwoEdges","BoxTurn","FlatFour","DecideFour","Receipts","Fifth","FineGrid","Sites","Boundary"]
variants=[
 ('Frames','SwapLaw','Quad w b a c p','Quad w b a c c','swap_law'),
 ('Shelter','UnitLaw','(mag u)','(mag zz)','unit_law'),
 ('Shelter','NoLaw','Deep w a b c p','Strict a b c p','no_law'),
 ('ThreeOnOne','BetweenLaw','inRange (xx a) (xx b) (xx c)','inRange (xx c) (xx b) (xx a)','between_law'),
 ('ThreeOnOne','ThreeLaw','Flat a b c','Flat a b a','three_law'),
 ('Threshold','StraightLaw','(negZ i) (negZ j)','i (negZ j)','straight_law'),
 ('Threshold','ThresholdLaw','ExistsEdge w','ExistsEdge noneN','threshold_law'),
 ('TwoEdges','RayLaw','Segment o b a','Segment o a b','ray_law'),
 ('TwoEdges','EdgesLaw','Area a b p','Area a b a','edges_law'),
 ('BoxTurn','FlexLaw','positive w','positive yesN','flex_law'),
 ('FlatFour','FlatLaw','Quad noneN','Quad yesN','flat_law'),
 ('DecideFour','PassLaw','Free w m','Free w (inMask bare)','pass_law'),
 ('DecideFour','CompleteLaw','four a b c p','four a b c a','complete_law'),
 ('Receipts','ExactlyLaw','Quad w a b c p','Quad w a b c a','exactly_law'),
 ('Receipts','LittleLaw','plus two two','plus two (plus two yesN)','little_law'),
 ('Fifth','FiveLaw','Scan yesN noneN','Scan (prod (plus two two) (prod (plus two two) (prod (plus two two) (prod (plus two two) (plus two two))))) noneN','five_law'),
 ('Fifth','CornerLaw','FitsAll yesN Kiss','FitsAll noneN Kiss','corner_law'),
 ('Fifth','SquareLaw','FitsAll noneN Square','FitsAll yesN Square','square_law'),
 ('Fifth','SmallGapLaw','(plus (plus two two) yesN)','(plus two two)','small_gap_law'),
 ('FineGrid','PriceLaw','Pixel n d0','Pixel n n','price_law'),
 ('FineGrid','MarginLaw','Cheaper n d0 a b p','Rate n d0 a b p','margin_law'),
 ('Boundary','OnListLaw','Letter a b c p','Letter b a c p','on_list_law'),
 ('Boundary','CountLaw','twentyThree','(plus twentyThree yesN)','count_law'),
 ('Boundary','NamedLaw','below d0 n','below n d0','named_law')]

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
    need(len(bodies)==131 and sum(k.endswith('Law')for k in bodies)==67,'statements')
    import csv
    data=sun/'examples/70-32.csv'
    with data.open(encoding='utf8')as f: rows=[(int(t['x']),int(t['y']))for t in csv.DictReader(f)]
    need(len(set(rows))==len(rows)==62,'field')
    points=dict(Field62=range(62),West=[1],East=[24],Inner=[4],DecoyA=[37],DecoyC=[44],DecoyP=[49],
                Five=[59,52,35,26,55],Kiss=[1,3,4,24],Peaks=[3,6,15,17,19,20,21,23,25,26,27,29,34,37,41,44,47,48,49,54,55,56,61])
    for key,ids in points.items():
        parsed=[(int(x),int(y)) for x,y in re.findall(r'pt\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?',bodies[key])]
        need(parsed==[rows[k]for k in ids],key)
    print('PASS field coordinates, both candidate triples, five, four and 23 fourth choices against',sha(data))
    return bodies
def verify(lang,bodies):
    lean=lang=='lean';ext='.lean'if lean else '.v'
    with TemporaryDirectory()as folder:
        d=Path(folder)
        def build(stem,fail=False):
            if lean:return run(d,'lean','-j1','-DwarningAsError=true','-o',stem+'.olean',stem+ext,bad=fail)
            return run(d,'rocq','c','-q',stem+ext,bad=fail)
        print(run(d,'lean'if lean else'rocq','--version').strip())
        deps=['SunflowerGaps','OneBend']
        names=[];qualified=[]
        for stem in deps+study:
            file=(here if stem in study else resolve(stem,lang))/(stem+ext)
            if stem in deps:
                need(sha(file)==pins[file.name],'pin drift '+file.name)
                if stem=='SunflowerGaps':need(sha(bend/lang/'pinned'/file.name)==sha(file),'copy differs')
            elif stem in study:
                code=file.read_text()
                need(not re.search(r'\b(admitted|sorry|admit|axioms?|unsafe|native_decide|native_compute|parameters?|vm_cast_no_check)\b',code,re.I),'unexpected shortcut')
                found=re.findall(r'(?m)^theorem (\w+)'if lean else r'(?m)^(?:Lemma|Theorem) (\w+)',code)
                names+=found
                qualified += [stem+'.'+x for x in found]
            print('Source',file.name,sha(file),flush=True)
            shutil.copyfile(file,d/file.name)
            build(stem)
        need(len(set(names))==len(names)==(173 if lean else 105),names)
        need(sum(x.endswith('_law') for x in names)==67,names)
        if lean:
            names=['SameGaps.'+s for s in names]
            (d/'Audit.lean').write_text('import Boundary\n'+''.join('#print axioms '+s+'\n'for s in names))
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
            (d/'Audit.v').write_text('Require Frames Shelter ThreeOnOne Threshold TwoEdges BoxTurn FlatFour DecideFour Receipts Fifth FineGrid Sites Boundary.\n'+''.join('Print Assumptions '+s+'.\n'for s in qualified))
            report=build('Audit')
            need(report.count('Closed under the global context')==len(names) and 'Axioms:'not in report,report[:500])
            run(d,'rocqchk','-silent','Boundary')
            print('PASS rocqchk and closed assumptions',*names,flush=True)
        if '--mutate'in sys.argv:
            if not lean:
                # A renamed control must resolve its own qualified references before we change its law.
                original=(d/'FineGrid.v').read_text().replace('FineGrid.','Bad.')
                (d/'Bad.v').write_text(original)
                build('Bad')
                print('PASS renamed Rocq control before changing PriceLaw and MarginLaw',flush=True)
            for stem,title,old,new,target in variants:
                code=(d/(stem+ext)).read_text()
                if not lean and stem=='FineGrid':code=original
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
