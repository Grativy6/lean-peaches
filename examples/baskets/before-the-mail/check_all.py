"""Check the all-sizes three-edit classification and sender law. All dependencies are local."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil,sys,os,subprocess,hashlib
here=Path(__file__).resolve().parent
desk=here.parent
peak=desk/'only-the-second'
mail=desk/'without-drawers'
if not __debug__:raise SystemExit('Keep Python checks enabled.')
def need(ok,x):
    if not ok:raise ValueError(x)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(d,*args,bad=False,out=subprocess.PIPE):
    p=subprocess.run(args,cwd=d,env=dict(os.environ,LEAN_PATH=str(d)),stdout=out,stderr=subprocess.PIPE,timeout=200)
    msg=((p.stdout or b'')+p.stderr).decode(errors='replace')
    need(p.returncode>0 if bad else p.returncode==0,(args,msg[-1600:]))
    if bad:need(not re.search(r'(timeout|time limit|memory exhausted|stack overflow|unknown (?:identifier|constant)|not found|syntax error|heartbeats|interrupted)',msg,re.I),msg[:900])
    return msg

lost=desk/'the-lost-slip'
pins={
  "TwoReadings.lean": "84e5ba93c78301e44e8d2221fc2949920d8da2375e0db2437b73e9419d6af32d",
  "RunNames.lean": "2aeaa77897aa11253b45479a15c710ae7315557c55d41d07004353a3393c7aea",
  "LineItems.lean": "0a109b74bb7ca217ab6baba10a50149028c321ee3d703f303484fa6876f22b40",
  "BlindTables.lean": "24c92b3d15ccadab06dfbba05ec6ac358ab8efaa5238951f82cfc9a0bd83e305",
  "SecondPeak.lean": "a7106d13bf2bc737ff63b1e86c0ce8475929faee8821a9f9bd82a44040fedd53",
  "Overlap.lean": "03bd68bae4c232d1b6a84cc36de97757be091305b2f4d18d7227ecaa3d50203d",
  "Ends.lean": "082b3df97209ff99215fe0038d9ff304e0e207063a99c6b76854ca388438665e",
  "PeelBack.lean": "5b5328206d9d673c042b5b88589c963177c16ff80aaf75316949c46b59080537",
  "OddGap.lean": "5fb31392b387e55057036991325a5d71e3456c8a68763506c655494a552aef22",
  "Postage.lean": "bfaa30a0eba1569867192904187c393685b59f450a28d7de2cbfb29ce72149a5",
  "TallyBook.lean": "3dd0011b5708d84a6b950e185b1394a4c10afdbbb611b0b2b992670bd371ddaf",
  "Labels.lean": "118de726789b5bc35e12e5a15d86acdd31688e92145319674398a61a95cc5039",
  "WhereFrom.lean": "b5e5733f343edfc2e92ca8481ed3306bbe875dbb780a313b852e1723d5dea3ff",
  "RunNames.v": "8a985693ad71d136aec812e5320998d0c99aa0b88122e7f1f2e95c231d05cbb2",
  "LineItems.v": "929f4654c1d2df134a799dcca7acfd46de45fc8b8c713a2572e5d6f81227776c",
  "BlindTables.v": "98cb7464c7337b62df2b0573b70b49eb2ea9506d1697afda028d4eb1dab0384e",
  "SecondPeak.v": "f4e60c03c8f596fce725c6d65a6d20b7ec11f3c35cadc6d9d46cf71bfc95c472",
  "Overlap.v": "d25963a40114a0754e4cc707ede6b1b81b59926c129772954b83f0e691899eb3",
  "Ends.v": "357e106a459f8aac856b7afa56dd81519caf49c8356eb1a160198f499bda7d9f",
  "PeelBack.v": "093e233dec4cbb605c6ef2adc14325d4ac8736f61bfe33d5a07cb16197757e86",
  "OddGap.v": "f14d5e52b4723b98193a390badabdca2380a65e08d12a8cad5a06778a3d5fa39",
  "Postage.v": "a416abad52bc3dd05774b70549471aec692a2d871060e269628ad02f0924675e",
  "TallyBook.v": "69b3980863816e9d85808271586553bdb09268bb3ab3df762cc848849638aadf",
  "Labels.v": "ef1453079bf953d5b66b5b5b9866669519f00356f0a807962c1c0a8622e02bfe",
  "WhereFrom.v": "f79b5f8dd7eaa9ceed455be111edc04ed62c09d0b736094e93fda434bc1c4f8b"
}
initial=['Overlap','Ends','PeelBack','OddGap','Postage','TallyBook','Labels','WhereFrom']
def resolve(stem,lang):
    if stem in initial:return lost
    return peak/lang if stem=='SecondPeak'else peak/lang/'pinned'
study=["Twice","Shadow","Levels","OneScale","CloseMail","RidgeGap","SmallCuts","Matches","Dispatch","Stamp","ColorsByHand","TwoStamps","Crossing"]
variants=[
 ('Twice','TwoLaw','times m two','times m one','two_law'),
 ('Twice','CarryLaw','Doubled a','Doubled (successor a)','carry_law'),
 ('Shadow','CrownLaw','leN k three','leN k four','crown_law'),
 ('Levels','TierLaw','times k (successor k)','times k k','tier_law'),
 ('Levels','MinimumLaw','leN four a','leN five a','minimum_law'),
 ('OneScale','OneScaleLaw','eqN m n','eqN m (successor n)','one_scale_law'),
 ('CloseMail','DiscardLaw','Near three u v','Near four u v','discard_law'),
 ('CloseMail','UnchangedLaw','sameBag r i1','sameBag s i2','unchanged_law'),
 ('RidgeGap','MaxLaw','(high r) four','(high r) three','max_law'),
 ('SmallCuts','SmallViewLaw','Visible m r','Visible (successor m) r','small_view_law'),
 ('Matches','ReduceLaw','Shape r t','sameBag r t','reduce_law'),
 ('Dispatch','ReplacementLaw','neN a three','neN a four','replacement_law'),
 ('Dispatch','TouchLaw','Between (Second m r) (Second m t)','Between (Second m r) (Second m blank)','touch_law'),
 ('Dispatch','EdgeLaw','Street r s i1 i2','Street r s i1 s','edge_law'),
 ('Stamp','SlipLaw','Protects Slips','Protects Chains','slip_law'),
 ('Stamp','FiveLaw','Protects Fives','Protects Chains','five_law'),
 ('Stamp','ChainLaw','Protects Chains','Protects Slips','chain_law'),
 ('Stamp','RefuteLaw','Trip two blank NewPeak','Trip one blank NewPeak','refute_law'),
 ('ColorsByHand','FolderLaw','(Floor t)','t','folder_law'),
 ('ColorsByHand','FreedomLaw','(ChooseBase f)','f','freedom_law'),
 ('ColorsByHand','FamilyLaw','(Follows f)','(Tidy f)','family_law'),
 ('TwoStamps','SharedLaw','Together f g','Together Slips Fives','shared_law'),
 ('TwoStamps','NameLaw','Protected f g','Guard f g','name_law'),
 ('TwoStamps','WireLaw','Slips Fives','Slips Chains','wire_law'),
 ('Crossing','OfficesLaw','Large) seventeen','Large) (successor seventeen)','offices_law'),
 ('Crossing','MistakeLaw','Fives two blank Seventeen','Fives one blank Seventeen','mistake_law'),
 ('Crossing','HoldLaw','Sends Fives one','Sends Slips one','hold_law'),
 ('Crossing','FileLaw','v blank Fifteen','v blank Seventeen','file_law')]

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
    need(len(bodies)==108 and sum(k.endswith('Law')for k in bodies)==62,'statements')
    return bodies
def verify(lang,bodies):
    lean=lang=='lean';ext='.lean'if lean else '.v'
    with TemporaryDirectory()as folder:
        d=Path(folder)
        def build(stem,fail=False):
            if lean:return run(d,'lean','-j1','-DwarningAsError=true','-o',stem+'.olean',stem+ext,bad=fail)
            return run(d,'rocq','c','-q',stem+ext,bad=fail)
        print(run(d,'lean'if lean else'rocq','--version').strip())
        deps=(['TwoReadings']if lean else[])+['RunNames','LineItems','BlindTables','SecondPeak']+initial
        names=[];qualified=[]
        for stem in deps+study:
            file=(here if stem in study else resolve(stem,lang))/(stem+ext)
            if stem in deps:
                need(sha(file)==pins[file.name],'pin drift '+file.name)
                if stem not in initial and stem!='SecondPeak':
                    equivalent=mail/lang/('' if stem=='BlindTables'else 'pinned')/file.name
                    need(sha(file)==sha(equivalent),'B57 and B58 no longer agree on '+stem)
            elif stem in study:
                code=file.read_text()
                need(not re.search(r'\b(admitted|sorry|admit|axioms?|unsafe|native_decide|native_compute|parameters?|vm_cast_no_check)\b',code,re.I),'unexpected shortcut')
                found=re.findall(r'(?m)^theorem (\w+)'if lean else r'(?m)^(?:Lemma|Theorem) (\w+)',code)
                names+=found
                qualified += [stem+'.'+x for x in found]
            print('Source',file.name,sha(file),flush=True)
            shutil.copyfile(file,d/file.name)
            build(stem)
        need(len(set(names))==len(names)==(109 if lean else 108),names)
        need(sum(x.endswith('_law') for x in names)==62,names)
        if lean:
            names=['BeforeMail.'+s for s in names]
            (d/'Audit.lean').write_text('import Crossing\n'+''.join('#print axioms '+s+'\n'for s in names))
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
            (d/'Audit.v').write_text('Require Twice Shadow Levels OneScale CloseMail RidgeGap SmallCuts Matches Dispatch Stamp ColorsByHand TwoStamps Crossing.\n'+''.join('Print Assumptions '+s+'.\n'for s in qualified))
            report=build('Audit')
            need(report.count('Closed under the global context')==len(names) and 'Axioms:'not in report,report[:500])
            run(d,'rocqchk','-silent','Crossing')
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
