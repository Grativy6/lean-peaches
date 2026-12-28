"""Paired check of eight finite-multiset modules using the B57 and B58 sources."""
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

pins={'TwoReadings.lean':'84e5ba93c78301e44e8d2221fc2949920d8da2375e0db2437b73e9419d6af32d',
   'RunNames.lean':'2aeaa77897aa11253b45479a15c710ae7315557c55d41d07004353a3393c7aea',
   'LineItems.lean':'0a109b74bb7ca217ab6baba10a50149028c321ee3d703f303484fa6876f22b40',
   'BlindTables.lean':'24c92b3d15ccadab06dfbba05ec6ac358ab8efaa5238951f82cfc9a0bd83e305',
   'SecondPeak.lean':'a7106d13bf2bc737ff63b1e86c0ce8475929faee8821a9f9bd82a44040fedd53',
   'RunNames.v':'8a985693ad71d136aec812e5320998d0c99aa0b88122e7f1f2e95c231d05cbb2',
   'LineItems.v':'929f4654c1d2df134a799dcca7acfd46de45fc8b8c713a2572e5d6f81227776c',
   'BlindTables.v':'98cb7464c7337b62df2b0573b70b49eb2ea9506d1697afda028d4eb1dab0384e',
   'SecondPeak.v':'f4e60c03c8f596fce725c6d65a6d20b7ec11f3c35cadc6d9d46cf71bfc95c472'}
def resolve(stem,lang):
    return peak/lang if stem=='SecondPeak'else peak/lang/'pinned'
study=['Overlap','Ends','PeelBack','OddGap','Postage','TallyBook','Labels','WhereFrom']
variants=[
 ('Overlap','DoubleLaw','(hits v y)','(hits u x)','double_law'),
 ('Ends','RepeatLaw','(leN two (hits (Strip off m a) (ratio m a)))','(leN three (hits (Strip off m a) (ratio m a)))','repeat_law'),
 ('Ends','NearScaleLaw','Near one','Near two','near_scale_law'),
 ('PeelBack','FirstLaw','Near two','Near four','first_law'),
 ('OddGap','UpperLaw','(high r) four','(high r) five','upper_law'),
 ('OddGap','SecondBagLaw','Near two','Near three','second_bag_law'),
 ('Postage','DistanceLaw','Trip two','Trip three','distance_law'),
 ('Postage','UniqueLaw','Trip one w t','Trip two w t','unique_law'),
 ('Postage','WitnessLaw','Trip one blank AfterOne','Trip zero blank AfterOne','witness_law'),
 ('Postage','SharpLaw','leN three','leN four','sharp_law'),
 ('TallyBook','PriceLaw','leN five','leN four','price_law'),
 ('TallyBook','DivideLaw','leN three','leN two','divide_law'),
 ('TallyBook','CountLaw','Near one','Near two','count_law'),
 ('Labels','StampedLaw','leN three','leN two','stamped_law'),
 ('Labels','WithoutLaw','Near two','Near one','without_law'),
 ('WhereFrom','ReflectionLaw','Centered q m a x','Centered off m a x','reflection_law'),
 ('WhereFrom','PairPriceLaw','Sheet off m r','Sheet lit m r','pair_price_law'),
 ('WhereFrom','AloneLaw','(hits (Sheet q m r) x) one','(hits (Sheet q m r) x) two','alone_law'),
 ('WhereFrom','CaseLaw','four) four','four) three','case_law')]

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
    need(len(bodies)==69 and sum(k.endswith('Law')for k in bodies)==43,'statements')
    return bodies
def verify(lang,bodies):
    lean=lang=='lean';ext='.lean'if lean else '.v'
    with TemporaryDirectory()as folder:
        d=Path(folder)
        def build(stem,fail=False):
            if lean:return run(d,'lean','-j1','-DwarningAsError=true','-o',stem+'.olean',stem+ext,bad=fail)
            return run(d,'rocq','c','-q',stem+ext,bad=fail)
        print(run(d,'lean'if lean else'rocq','--version').strip())
        deps=(['TwoReadings']if lean else[])+['RunNames','LineItems','BlindTables','SecondPeak']
        names=[];qualified=[]
        for stem in deps+study:
            file=(here if stem in study else resolve(stem,lang))/(stem+ext)
            if stem in deps:
                need(sha(file)==pins[file.name],'pin drift '+file.name)
                if stem!='SecondPeak':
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
        need(len(set(names))==len(names)==(66 if lean else 62),names)
        need(sum(x.endswith('_law') for x in names)==43,names)
        if lean:
            names=['LostSlip.'+s for s in names]
            (d/'Audit.lean').write_text('import WhereFrom\n'+''.join('#print axioms '+s+'\n'for s in names))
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
            (d/'Audit.v').write_text('Require Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom.\n'+''.join('Print Assumptions '+s+'.\n'for s in qualified))
            report=build('Audit')
            need(report.count('Closed under the global context')==len(names) and 'Axioms:'not in report,report[:500])
            run(d,'rocqchk','-silent','WhereFrom')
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
