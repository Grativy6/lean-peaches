"""Replay the bridge to B18, B19 and B21 with no third-party package imports."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys,os,re,subprocess,shutil,hashlib
here=Path(__file__).resolve().parent
desk=here.parent
base=desk/'which-rows'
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
variants=[
 ('PeakLaw','upper n l x','lower n l x','peak_law'),
 ('AgreementLaw','CrossRows n m l q','CrossRows n l m q','agreement_law'),
 ('HoldLaw','addN p q','addN p p','hold_law'),
 ('TradeLaw','addN (addN p q) w','addN p w','trade_law'),
 ('FullLaw','double r','r','full_law'),
 ('KeepLaw','zero zero zero','zero zero one','keep_law')]
def need(ok,x):
    if not ok:raise ValueError(x)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(d,*args,bad=False,out=subprocess.PIPE):
    r=subprocess.run(args,cwd=d,env=dict(os.environ,LEAN_PATH=str(d)),timeout=240,
        stdout=out,stderr=subprocess.PIPE)
    s=((r.stdout or b'')+r.stderr).decode(errors='replace')
    if bad:need(r.returncode>0 and re.search(r'error[:( ]',s,re.I),(args,s[:800]))
    else:need(not r.returncode and not re.search(r'warning[: (]|sorryAx|admitted',s,re.I),(args,s[-900:]))
    return s
def statements():
    blocks=[q.strip().split('\n',1) for q in (here/'Window.terms').read_text().split('@@ ') if q.strip()]
    bodies=dict(blocks)
    need(len(blocks)==len(bodies)==23 and sum(k.endswith('Law')for k in bodies)==10,'inventory')
    for file,head,end in [('Window.lean','def','\n\n'),('Window.v','Definition','\n.\n')]:
        text=(here/file).read_text()
        for n,body in bodies.items():
            match=re.search('(?m)^'+head+' '+n+r' : ([^\n]+) :=\n',text)
            need(match and text[match.end():].startswith(body+end),n)
    print('PASS 23 shared bodies including 10 law statements',sha(here/'Window.terms'),flush=True)
    return bodies
def verify(lang,bodies):
    lean=lang=='lean';ext='.lean'if lean else '.v'
    with TemporaryDirectory()as folder:
        d=Path(folder)
        def build(stem,fail=False):
            if lean:return run(d,'lean','-j2','-DwarningAsError=true','-o',stem+'.olean',stem+ext,bad=fail)
            return run(d,'rocq','c','-q',stem+ext,bad=fail)
        print(run(d,'lean'if lean else'rocq','--version').strip())
        deps=(['TwoReadings']if lean else[])+['RunNames','Retired','CompleteTable','Keep']
        for stem in deps+['Window']:
            file=(here if stem=='Window'else base/lang if stem=='Keep'else base/lang/'pinned')/(stem+ext)
            if stem in deps:
                need(sha(file)==pins[file.name],'pin drift '+file.name)
                if stem in ['Retired','CompleteTable']:
                    kit=desk/('one-receipt-two-desks'if stem=='Retired'else'missing-row')
                    need(sha(file)==sha(kit/lang/file.name),stem)
                    need(sha(base/'common'/(stem+'.terms'))==sha(kit/'common'/(stem+'.terms')),stem+' text')
            print('Source',file.name,sha(file))
            shutil.copyfile(file,d/file.name)
            build(stem)
        code=(d/('Window'+ext)).read_text()
        need(not re.search(r'\b(admitted|sorry|admit|axioms?|unsafe|native_decide|native_compute|parameters?|vm_cast_no_check)\b',code,re.I),'unexpected shortcut')
        names=re.findall(r'(?m)^theorem (\w+)'if lean else r'(?m)^(?:Lemma|Theorem) (\w+)',code)
        need(len(set(names))==len(names)==19,names)
        if lean:
            names=['QuietLine.'+s for s in names]
            (d/'Audit.lean').write_text('import Window\n'+''.join('#print axioms '+s+'\n'for s in names))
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
            (d/'Audit.v').write_text('Require Window.\n'+''.join('Print Assumptions Window.'+s+'.\n'for s in names))
            report=build('Audit')
            need(report.count('Closed under the global context')==len(names) and 'Axioms:'not in report,report[:500])
            run(d,'rocqchk','-silent','Window')
            print('PASS rocqchk and closed assumptions',*names,flush=True)
        if '--mutate'in sys.argv:
            for title,old,new,target in variants:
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
