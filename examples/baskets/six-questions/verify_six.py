"""Build and check the full paired reduction of B12. Uses no model or external Python packages."""
from pathlib import Path
import sys,os,re,shutil,tempfile,hashlib,subprocess,time
root=Path(__file__).resolve().parent
source=root.parent/'three-explanations'
pins={
 'ThirdChoice.lean':'f44147db98e0e6a746a063123139dfcc4f171ee6e789a95e8fc7199ed0cfd642',
 'ThirdChoice.v':'9985b87737a6de290f78a8cc486e4ce69177a1347a09d78789a41a077aab9145',
 'Overlap.lean':'6d3c67b72d0d5319e42525b52c5774cc7741588cde563e8cbcfb0472eb5f8337',
 'Printer.lean':'14450bfec03832b2872ba9445320d6716b864bb84649ef1207278f2223ce3a01',
 'RunNames.lean':'2aeaa77897aa11253b45479a15c710ae7315557c55d41d07004353a3393c7aea',
 'TwoReadings.lean':'84e5ba93c78301e44e8d2221fc2949920d8da2375e0db2437b73e9419d6af32d',
 'Overlap.v':'2e2d0ad5d3c44f484a479575c23c672af9980924c17bb50be7a4105feb6df5bb',
 'Printer.v':'4c7b79487fc23a15a8520991034021a34926cc9536cf69c25f4ef8516a03e6b6',
 'RunNames.v':'8a985693ad71d136aec812e5320998d0c99aa0b88122e7f1f2e95c231d05cbb2'}
units=['Board','Grouping','Bottleneck','Cases','Six']
def need(ok,msg):
    if not ok:raise ValueError(msg)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def emit(*args):print(*args,flush=True)
def run(d,*args,fail=False,stdout=subprocess.PIPE):
    p=subprocess.run(args,cwd=d,env=dict(os.environ,LEAN_PATH=str(d),LEAN_NUM_THREADS='1'),timeout=600,
                     stdout=stdout,stderr=subprocess.PIPE)
    s=((p.stdout or b'')+p.stderr).decode(errors='replace')
    if fail:need(p.returncode>0 and re.search('error[:( ]',s,re.I),('expected a diagnostic',args,s[-800:]))
    else:need(p.returncode==0 and not re.search('sorryAx|admitted|warning[: ]',s,re.I),(args,s[-1300:]))
    return s
def statement_check():
    blocks=[s.strip().split('\n',1) for s in (root/'Six.terms').read_text().split('@@ ')if s.strip()]
    need([name for name,_ in blocks]==['Room','BottleneckLaw','FiveLaw','SixLaw'],'body inventory')
    for ext in ('lean','v'):
        text=(root/('Six.'+ext)).read_text()
        for name,body in blocks:
            left=('def 'if ext=='lean'else'Definition ')+name+' : '
            ty=(('Nat → 'if ext=='lean'else'nat -> ')if name=='Room'else'')+'Prop'
            expected=left+ty+' :=\n'+body+('\n\n'if ext=='lean'else'\n.\n')
            need(text.count(expected)==1,name)
    emit('PASS Room and three shared statements',digest(root/'Six.terms'))
def compile_one(d,lean,name,fail=False):
    if lean:return run(d,'lean','-j1','-DwarningAsError=true','-o',name+'.olean',name+'.lean',fail=fail)
    return run(d,'rocq','c','-q',name+'.v',fail=fail)
def verify(lean):
    suffix='.lean' if lean else '.v'
    lib=source/('lean'if lean else'rocq')
    deps=['RunNames','Printer','Overlap','ThirdChoice']
    if lean:deps.insert(0,'TwoReadings')
    with tempfile.TemporaryDirectory() as td:
        d=Path(td);names=[]
        emit(run(d,('lean' if lean else 'rocq'),'--version').strip())
        for name in deps+units:
            folder=root if name in units else (lib if name=='ThirdChoice' else lib/'pinned')
            p=folder/(name+suffix);src=p.read_text(encoding='utf8')
            if name in deps:need(pins[p.name]==digest(p),'changed dependency '+p.name)
            else:
                need(not re.search(r'\b(sorry|admit|admitted|axioms?|native_decide|native_compute|unsafe|abort|parameters?|vm_cast_no_check)\b',src,re.I),p.name)
                names.extend(re.findall(r'(?m)^theorem (\w+)' if lean else r'(?m)^(?:Theorem|Lemma) (\w+)',src))
            emit('Source',p.name,digest(p))
            shutil.copyfile(p,d/p.name)
            compile_one(d,lean,name)
        need(len(set(names))==len(names)==(40 if lean else 29),names)
        if lean:
            names=['SixQuestions.'+n for n in names]
            (d/'Audit.lean').write_text('import Six\n'+''.join('#print axioms '+n+'\n'for n in names))
            lines=compile_one(d,True,'Audit').splitlines()
            for n,line in zip(names,lines,strict=True):
                m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
                need(m and m[1]==n and (not m[2] or set(m[2].split(', '))<={'propext','Quot.sound','Classical.choice'}),line)
                emit(line)
            if '--dual'in sys.argv:
                export=d/'terms.ndjson'
                with export.open('xb')as f:run(d,'leanexport','Audit','--',*names,stdout=f)
                h=digest(export)
                emit('One Lean export',h,export.stat().st_size,'bytes')
                need('Lean default kernel accepts'in run(d,'leanchecker','--from-export',str(export)),'kernel')
                emit('PASS leanchecker')
                logs=run(d,'lean4lean','-v','--import',str(export))
                tested={s.split('adding thmDecl ',1)[1].split()[0]for s in logs.splitlines()if 'adding thmDecl ' in s}
                need(set(names)<=tested and h==digest(export),'export coverage')
                emit('PASS lean4lean on same export, all',len(names),'named results')
        else:
            (d/'Audit.v').write_text('Require Import Board Grouping Bottleneck Cases Six.\n'+''.join('Print Assumptions '+n+'.\n'for n in names))
            lines=compile_one(d,False,'Audit')
            need(lines.count('Closed under the global context')==len(names)and 'Axioms:' not in lines,lines[:640])
            emit('Closed results',*names)
            run(d,'rocqchk','-silent','Six')
            emit('PASS rocqchk with dependencies')
        if '--mutate'in sys.argv:
            for left,right in [('Room five','Room six'),('leN six budget','leN five budget'),
                               ('Guaranteed three t three','Guaranteed three t two')]:
                p=d/('Bad'+suffix);text=(d/('Six'+suffix)).read_text()
                need(text.count(left)==1,left)
                bad=text.replace(left,right)
                p.write_text(bad)
                msg=compile_one(d,lean,'Bad',True)
                nums=re.findall(r'Bad\.lean:(\d+):|Bad\.v", line (\d+)',msg)
                n=min(int(a or b)for a,b in nums)
                limit=bad[:bad.index(('theorem 'if lean else'Theorem ')+'five_law')].count('\n')+1
                expected={'Room five':(30,38),'leN six budget':(36,45),'Guaranteed three t three':(28,34)}
                diagnostic=('mismatch' in msg.lower()) if lean else (
                    ('Error: Not convertible.'in msg) if left=='leN six budget' else 'expected to have type' in msg)
                need(n>=limit and n==expected[left][0 if lean else 1] and diagnostic,(n,msg[:530]))
                emit('REJECT',suffix,left,'to',right,'in proof at line',n)
            # Restrict the certificate to one speaker. The unrestricted soundness proof must fail.
            sub=Path(td)/'speaker';sub.mkdir()
            for name in deps:
                for extension in (['.olean','.lean'] if lean else ['.vo','.v']):
                    shutil.copyfile(d/(name+extension),sub/(name+extension))
            for name in units[:3]:
                s=(d/(name+suffix)).read_text()
                if name=='Board':
                    k='[true,false].all (fun a' if lean else '(menus a groups)) [true;false]'
                    need(s.count(k)==1,'speaker mutation')
                    s=s.replace(k,k.replace('false','true'))
                (sub/(name+suffix)).write_text(s)
                msg=compile_one(sub,lean,name,name=='Bottleneck')
            if lean:
                need('Bottleneck.lean:' in msg and 'unsolved goals' in msg and 'false' in msg,msg[:500])
            else:
                need('Bottleneck.v", line 181,' in msg and 'true = false' in msg and
                     'Cannot infer an existential variable' in msg,msg[:500])
            emit('REJECT',suffix,'omit the second speaker in the certificate, detected in Bottleneck')
        emit('PASS',suffix,len(names),'named results')
if __name__=='__main__':
    statement_check()
    if '--rocq-only' not in sys.argv:verify(True)
    if '--lean-only' not in sys.argv:verify(False)
