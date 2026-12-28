"""Replay all ten transitions in a temporary directory. Uses the geometry from B82."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil,sys,os,subprocess,hashlib
from clocks import here,kit,need,sha,clocks,readings
if not __debug__:raise SystemExit("Keep checks enabled.")
parent=kit/'one-corner'
def run(d,*args,bad=False,out=subprocess.PIPE):
    p=subprocess.run(args,cwd=d,env=dict(os.environ,LEAN_PATH=str(d)),stdout=out,stderr=subprocess.PIPE,timeout=5600)
    msg=((p.stdout or b'')+p.stderr).decode(errors='replace')
    need(p.returncode>0 if bad else p.returncode==0,(args,msg[-1600:]))
    if bad:need(not re.search(r'(timeout|time limit|memory exhausted|stack overflow|unknown (?:identifier|constant)|not found|syntax error|heartbeats|interrupted)',msg,re.I),msg[:900])
    return msg

study=["Tilt","Limit","Agreement","Decisions","Windows","Run7to8","Run7to9","Run7to10","Run7to11","Run8to9","Run8to10","Run8to11","Run9to10","Run9to11","Run10to11","Axes"]
deps=['Guard','Sweep','BandCases']
pins=dict(zip(['Guard.lean','BandCases.lean','Sweep.lean','Guard.v','BandCases.v','Sweep.v'],[
 'f76b342a9cabd22d8c9ff048c417b4734860c555852f7c8d45e3912d2e0d9e51',
 'ea893da7c8bd0cd8923258ef37a57e34ae2e294b2a207805393fa0647caf62c2',
 'a1580d46e4edbad8dfc6b9411088370f5bf1f8e0a7cf9a1cdd0b8b4a0a3b4115',
 '7a16211591d134bc18c6d32be82b5a850ff3ee4fc778b260d7db01f30edb4389',
 'dfbc8c57bf76f7ae90a1f182c872527a3b1591e46aafe2206b987185b1ec378d',
 '324cdc9f4dbfe7d04f40742c59e2f5bac629cc2603e370d3a7d75f536221dd46'],strict=True))
variants=[
 ('Tilt','20 * turn','19 * turn','tilt_area'),
 ('Axes','400 * det','399 * det','signs_transfer'),
 ('Limit','sideI b (a+2)','sideI b (a+3)','at_site'),
 ('Windows','sideI n (u+k+1)','sideI n (u+k+2)','upper_law'),
 ('Run10to11','8281000000000','8282000000000','r10to11_grid'),
 ('Run10to11','bothOK r10to11Fine 4','bothOK r10to11Fine 3','r10to11_class'),
 ('Run10to11','bothOK r10to11Fine 4','bothOK r10to11Fine 5','r10to11_class'),
 ('Run10to11','negativeLead r10to11Book = 27','negativeLead r10to11Book = 28','r10to11_count')]

def verify_sources():
    names={};seen=set()
    for stem in study:
        terms=here/(stem+'.terms')
        entries={}
        for block in terms.read_text().split('@@ '):
            if not block.strip():continue
            name,body=block.strip().split('\n',1)
            need(name not in entries,name)
            entries[name]=body
        names[stem]=entries.pop('names').splitlines()
        for n in names[stem]:
            need(n not in seen,n)
            seen.add(n)
        for ext,head,sep,label in [('.lean','def','\n','theorem'),('.v','Definition','.\n','Theorem')]:
            f=here/(stem+ext);data=f.read_text()
            need(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?|vm_cast_no_check)\b',data,re.I),'unexpected shortcut '+stem)
            need(re.findall(r'(?m)^'+label+r' (\w+)',data)==names[stem],f.name)
            for k,v in entries.items():
                need(data.count(head+' '+k+' :=\n  '+v+sep)==1,(f.name,k))
        if stem.startswith('Run'):
            a,b=map(int,stem[3:].split('to'));v='r'+stem[3:]
            for tag,j in [('Old',a),('Fine',b)]:
                centers=[(int(x),int(y)) for x,y in re.findall(r'pairI (\d+) \((-?\d+)\)',entries[v+tag])]
                need(centers==[(2*x,2*y)for x,y in readings(clocks[a],j)],stem)
            need(entries[v+'Calibration']==f'calB {10**a} {10**(b-a)} '+ ' '.join(map(str,clocks[a]))+' '+v+'Old '+v+'Fine',v)
            need(entries[v+'Book']==f'book {10**(b-a)} '+v+'Old '+v+'Fine',v)
        print('PASS matched definitions',len(entries),stem,sha(terms),flush=True)
    need(len(seen)==83,'inventory')
    print('PASS',len(seen),'matched public names. Compare statement types and primitive interfaces separately.')
    return names

def verify(lang,table):
    lean=lang=='lean';ext='.lean'if lean else '.v'
    with TemporaryDirectory()as folder:
        d=Path(folder)
        def build(stem,fail=False):
            if lean:return run(d,'lean','-j1','-DwarningAsError=true','-o',stem+'.olean',stem+ext,bad=fail)
            return run(d,'rocq','c','-q',stem+ext,bad=fail)
        print(run(d,'lean'if lean else'rocq','--version').strip())
        names=[]
        for stem in deps+study:
            file=(parent/lang if stem in deps else here)/(stem+ext)
            if stem in deps:need(sha(file)==pins[file.name],'B82 pin '+file.name)
            else:names.extend(('LastDigit.'if lean else stem+'.')+n for n in table[stem])
            print('Source',file.name,sha(file),flush=True)
            shutil.copyfile(file,d/file.name)
            build(stem)
        if '--mutate'in sys.argv:
            for stem,old,new,target in variants:
                text=(d/(stem+ext)).read_text()
                if (stem,old)==('Tilt','20 * turn')and not lean:old,new='20*turn','19*turn'
                if stem=='Axes'and not lean:old,new='400 * det','399 * det'
                need(text.count(old)==1,(stem,old))
                alt=text.replace(old,new)
                (d/('Bad'+ext)).write_text(alt)
                msg=build('Bad',True)
                loc=int(re.search(r'Bad\.lean:(\d+):'if lean else r'Bad\.v", line (\d+),',msg)[1])
                before=alt.splitlines()[:loc]
                where=[s.split()[1]for s in before if s.startswith(('theorem ','Theorem '))]
                need(where and where[-1]==target,(target,loc,msg[:260]))
                print('REJECT',ext,stem,old,'->',new,'at',target,loc,flush=True)
        if lean:
            (d/'Audit.lean').write_text(''.join('import '+s+'\n'for s in study)+''.join('#print axioms '+s+'\n'for s in names))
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
                print('PASS leanchecker',h,flush=True)
                logs=run(d,'lean4lean','-v','--import',str(data))
                covered={s.split('adding thmDecl ',1)[1].split()[0] for s in logs.splitlines()if 'adding thmDecl 'in s}
                need(set(names)<=covered and h==sha(data),'export coverage')
                print('PASS leanchecker and lean4lean on same export',h,flush=True)
        else:
            (d/'Audit.v').write_text('Require '+' '.join(study)+'.\n'+''.join(
                'Goal True. Proof. idtac "CHECK '+k+'". exact I. Qed.\nPrint Assumptions '+k+'.\n' for k in names))
            report=build('Audit').split('CHECK ')[1:]
            for key,block in zip(names,report,strict=True):
                name,body=block.split('\n',1)
                need(name.strip()==key,key)
                if body.strip()=='Closed under the global context': print(key,'closed');continue
                allowed={'ClassicalDedekindReals.sig_forall_dec','FunctionalExtensionality.functional_extensionality_dep'}
                found=set(re.findall(r'(?m)^([\w.]+)\s*:',body.split('Axioms:',1)[1]))
                need(found and found<=allowed and not key.endswith(('_grid','_class','_count','_frame')),key)
                print(key,','.join(sorted(found)))
            print('PASS assumption inventory',flush=True)
            run(d,'rocqchk','-silent','Audit')
            print('PASS rocqchk including real-number dependencies',flush=True)
        print('PASS',lang,len(names),'public names')
if __name__=='__main__':
    rows=verify_sources()
    if '--sources'in sys.argv:sys.exit(0)
    if '--lean-only'not in sys.argv:verify('rocq',rows)
    if '--rocq-only'not in sys.argv:verify('lean',rows)
