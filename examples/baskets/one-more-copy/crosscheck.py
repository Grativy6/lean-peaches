"""Replay the rarest-type test and every pair of caps. Check any supplied setting separately."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import (build,call,ask,request,profile,display,trial as choose,summary,
                   names,flags,witness,enumerate_settings)
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def number(s):
    require(type(s) is str and re.fullmatch('0|[1-9][0-9]{0,5}',s),'Use unsigned decimal digits without leading zeroes')
    return int(s)

def parse(req):
    require(type(req) is str and req.isascii() and len(req)<=8192 and
            not re.search(r'[^ -~]',req),'Short ASCII requests only')
    fields=req.split()
    require(len(fields)==6 and fields[0]=='test','Expected test k alarm rechecks additions labels')
    k,z,p,a=map(number,fields[1:5])
    w=[] if fields[5]=='-' else list(map(number,fields[5].split(',')))
    require(z in (2,7),'Choose 2 or 7')
    require(k<=136 and len(w)<=320 and max(p,a)<=320,'Use up to 136 kinds and 320 positions or allowance units')
    require(all(x<=k+1 for x in w),'Use 0 for conflicts, k+1 for compatible extras')
    return k,z,p,a,w

def programs(d):return [build(d,i) for i in (0,3)],build(d,3,'slots'),build(d,3,'cover')

def trial(progs,req):
    k,z,p,a,w=parse(req)
    req=' '.join(req.split())
    tools,old,panel=progs
    r=profile(k,w)
    chosen=choose(k,w,r,z,p,a)
    for exe in tools:require(call(exe,[ask(k,w),req])==[display(r),summary(chosen)],'Reader disagreement')
    trial_line=witness(k,w,z,chosen)
    if trial_line:
        require(call(old,[trial_line[0]])[0].startswith(f'score {z} '),'Wrong warning in slot reader')
    earlier=call(panel,[f'cover {k} usable {names(w)}'])[0].split()
    seen={int(item.split(':')[0]) for item in earlier[1:]}
    require((len(seen)==15)==r['full'] and (2 in seen)==bool(r['two']) and
            (7 in seen)==bool(r['seven']) and (9 in seen)==r['nine'],'Earlier panel')
    if len(w)<=7 and k<=8:
        reachable,options,_=enumerate_settings(k,w)
        require(reachable==seen,'Whole table differs')
        require(any(i<=p and j<=a for i,j in options[z])==bool(trial_line),'No such setting')
    return dict(request=req,response=summary(chosen),**r,**chosen)

def samples():
    return ['test 4 7 1 2 0,0,1,5,5','test 4 2 3 0 0,0,1,5,5','test 4 7 1 2 0,0,1,1,5',
            'test 4 2 4 4 0,0,1,1,5','test 6 7 2 4 0,0,0,1,7,7',
            'test 6 7 2 3 0,0,0,1,7,7','test 6 2 3 7 0,0,0,1,7,7',
            'test 5 2 4 0 0,0,1,1,6,6','test 5 7 2 2 0,0,0,1,1,6',
            'test 0 2 0 0 -','test 3 7 0 0 0,0,4,4','test 3 2 2 1 1,2,4',
            'test 3 7 1 0 0,0,2,1','test 7 2 2 4 2,3,4,5',
            'test 7 2 2 4 0,3,3,2,8,8']

def render(rows,lean):
    out=[(ROOT/'proof'/('Reader.lean' if lean else 'Reader.v')).read_text().rstrip()]
    def array(xs):return '['+(', ' if lean else ';').join(map(str,xs))+']'
    def flags(xs):return array('true' if x else 'false' for x in xs)
    def table(n,values,mask=False):
        data=flags(values) if mask else array(values)
        lo='false' if mask else '0'
        typ='Bool' if mask else 'Nat'
        out.append(f'def {n} (i : Nat) : {typ} := {data}[i]?.getD {lo}' if lean else
                   f'Definition {n} (i : nat) : {typ.lower()} := nth i {data} {lo}.')
    def proof(name,stmt,command):
        if lean:out.append(f'theorem {name} : {stmt} := by\n  exact {command}')
        else:out.append(f'Theorem {name} : {stmt}.\nProof. exact ({command}). Qed.')
    refl=' rfl' if lean else ' eq_refl'
    def truth(b):return str(bool(b)).lower()
    join=' ∧ ' if lean else ' /\\ '
    iff=' ↔ ' if lean else ' <-> '
    for j,r in enumerate(rows):
        k,z,p,a,w=parse(r['request']);n=len(w)
        out.append('')
        table('raw'+str(j),w);table('freq'+str(j),r['counts'])
        arg=f'{k} {n} raw{j}'
        top=f"{arg} freq{j} {r['bad']} {r['missing']} {r['spare']} {truth(r['nine'])}"
        proof(f'file_{j}',f'TallySheet {top}',f'checkSheet {top}'+refl*5)
        c=r['copies'];m=r['missing']
        if c is not None:
            x=r['rare_id']-1;key=f'{arg} {x}'
            proof(f'least_{j}',f'Lightest {key}{join}Multiplicity {n} raw{j} {x}={c}',
                   f'minimum {key} {c}'+refl*4)
        both=[];limits={}
        for h in (False,True):
            tag='seven' if h else 'two'
            if c is None:
                b,t=1,0
                step=f'noKind {arg} {truth(h)}'+refl
            else:
                b=c if h else c+r['bad'];t=min(m,max(r['bad']-1,0) if h else n)
                if r[tag] is not None:b,t=r[tag]
                explicit='' if lean else f'{key} {c} '
                step=f'limits {explicit}least_{j} {truth(h)} {b} {t} {m}'+refl*3
            limits[tag]=(b,t)
            both.extend((b,t))
            proof(f'{tag}_{j}',f'Bounds {arg} {truth(h)} {b} {t} {m}',step)
        params='' if lean else top+' '+' '.join(map(str,both))+' '
        x2,x7,full=truth(r['two']),truth(r['seven']),truth(r['full'])
        claim=join.join([f'(Reach {arg} lit two{iff}{x2}=true)',f'(Reach {arg} lit Seven{iff}{x7}=true)',
                         f'(EveryCode {arg} lit{iff}{full}=true)'])
        proof(f'all_{j}',claim,f'complete {params}file_{j} two_{j} seven_{j} {x2} {x7} {full}'+refl*3)
        h=truth(z==7);tag='seven' if z==7 else 'two'
        b,t=limits[tag]
        lo=r.get('first',max(b,m-a));hi=r.get('last',min(p,t))
        yes=truth(r['status']=='fits')
        cap=f'{p} {a} {lo} {hi} {yes}'
        explicit='' if lean else f'{arg} {h} {b} {t} {m} '
        proof(f'choice_{j}',f'ChoiceClaim {arg} {h} {cap}',f'checkChoice {explicit}{tag}_{j} {cap}'+refl*3)
        if r['status']=='fits':
            require(r['used_old']==lo and len(r['locks'])==n,'Incorrect witness length or allowance')
            table('pin'+str(j),r['locks'],True)
            q=r['used_new']
            params=f'{arg} {h} {p} {a} {lo} {hi} {q} pin{j}'
            last=(f'(∀i u, Mix {arg} {h} i u → i≤{p} → u≤{a} → {lo}≤i)' if lean else
                  f'(forall i u, Mix {arg} {h} i u -> i<={p} -> u<={a} -> {lo}<=i)')
            le='≤' if lean else '<='
            stmt=join.join([f'Run {arg} lit (Alarm {h}) pin{j} {lo} {q}',f'{lo}{le}{p}',f'{q}{le}{a}',last])
            proof(f'run_{j}',stmt,f'checkRun {params} choice_{j}'+refl*5)
    return '\n'.join(out)+'\n'

def all_names(rows):
    out=['checkSheet','minimum','limits','noKind','complete','checkChoice','checkRun']
    for i,r in enumerate(rows):
        out.extend(f'{name}_{i}' for name in ['file','two','seven','all','choice'])
        if r['copies'] is not None:out.append(f'least_{i}')
        if r['status']=='fits':out.append(f'run_{i}')
    return out

def sources(rows):
    return {'Invoice.lean':render(rows,True).encode(),'Invoice.v':render(rows,False).encode()}

def prepare(d):
    shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
    require('4.37.0-rc1' in run(d,'lean','--version'),'Lean version')
    for name in [*PINS,LEAN.stem]:
        p=LEAN if name==LEAN.stem else ROOT/'lean/pinned'/(name+'.lean')
        if name in PINS:require(digest(p)==PINS[name],name)
        shutil.copyfile(p,d/p.name)
        run(d,'lean','-j2','-DwarningAsError=true','-o',name+'.olean',p.name)
    for p in (OLD,*(ROOT/'rocq/pinned'/(k+'.v') for k in EXTRA),ROCQ):
        shutil.copyfile(p,d/p.name)
        run(d,'rocq','c','-q',p.name)

def replay(d,files,rows,extras=()):
    # Always compile freshly constructed proof terms, even during a comparison.
    for name in ('Invoice.lean','Invoice.v'):(d/name).write_bytes(files[name])
    run(d,'lean','-j2','-DwarningAsError=true','-o','Invoice.olean','Invoice.lean')
    names=all_names(rows)+list(extras)
    (d/'Detail.lean').write_text('import Invoice\n'+''.join('#print axioms '+k+'\n' for k in names))
    report=run(d,'lean','-j2','-DwarningAsError=true','Detail.lean').strip()
    lines=report.splitlines()
    require(len(lines)==len(names),'Lean claim count')
    for name,v in zip(names,lines):
        a=re.fullmatch("'"+name+r"' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",v)
        require(a and (not a[1] or set(a[1].split(', '))<={'propext','Quot.sound','Classical.choice'}),v)
    print(report)
    nd=d/'Receipt.ndjson'
    with nd.open('wb') as f:run(d,'leanexport','Invoice','--',*names,stream=f)
    h=digest(nd)
    require('Lean default kernel accepts' in run(d,'leanchecker','--from-export',str(nd)),'Lean replay')
    out=run(d,'lean4lean','-v','--import',str(nd))
    added={l.split('adding thmDecl ',1)[1].split()[0] for l in out.splitlines() if 'adding thmDecl ' in l}
    require(set(names)<=added and h==digest(nd),'lean4lean receipt')
    print('PASS Lean receipt in both readers',h,flush=True)
    run(d,'rocq','c','-q','Invoice.v')
    (d/'Detail.v').write_text('Require Invoice.\n'+''.join('Print Assumptions Invoice.'+k+'.\n' for k in names))
    proof=run(d,'rocq','c','-q','Detail.v')
    require(proof.count('Closed under the global context')==len(names) and 'Axioms:' not in proof,proof)
    run(d,'rocqchk','-silent','Invoice')
    print('PASS Rocq receipt and dependency check',digest(d/'Invoice.v'),flush=True)


if __name__=='__main__':
    import copy
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        rows=[trial(progs,s) for s in samples()]
        for item in rows:print(item['request'],'=>',item['response'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(rows[i])
            b.update(change)
            return b
        controls=[
            ('change a multiplicity',tweak(0,counts=[2,0,0,0]),'checkSheet'),
            ('count a spare as missing',tweak(0,spare=1),'checkSheet'),
            ('misclassify 9',tweak(0,nine=False),'checkSheet'),
            ('choose a more common kind',tweak(14,rare_id=3,copies=2),'minimum'),
            ('choose an absent kind',tweak(0,rare_id=2),'minimum'),
            ('alter the seven threshold',tweak(0,seven=[1,2]),'limits'),
            ('erase a reachable code',tweak(0,seven=None),'complete'),
            ('accept the duplicate',tweak(2,full=True),'complete'),
            ('declare a feasible request absent',tweak(0,status='absent'),'checkChoice'),
            ('shrink a nonempty interval',tweak(4,last=1),'checkChoice'),
            ('same count different protected slot',tweak(0,locks=[0,1,1,1,1]),'checkRun'),
            ('fewer additions than promised',tweak(0,used_new=1),'checkRun')]
        for reason,entry,step in controls:
            for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                             (False,['rocq','c','-q','Wrong.v'])]:
                p=d/cmd[-1]
                body=render([entry],lean)
                p.write_text(body,encoding='utf8',newline='\n')
                msg=run(d,*cmd,error=True)
                loc=re.search(r'Wrong\.lean:(\d+):' if lean else r'Wrong\.v", line (\d+),',msg)
                lines=[i for i,s in enumerate(body.splitlines(),1) if
                       ('exact '+step+' ' if lean else 'exact ('+step+' ') in s]
                expected=(('mismatch','evaluates to','false','tactic `decide` failed') if lean else
                          ('expected to have type','unable to unify','not a reflexive relation'))
                require(loc and int(loc[1]) in lines and any(x in msg.lower() for x in expected)
                    and not re.search('timeout|heartbeats|unknown identifier|not found|syntax error',msg,re.I),msg[:850])
                print('REJECT',reason,p.name,digest(p))
        print('PASS',len(rows),'targets,',len(all_names(rows)),'audited declarations and',len(controls),'rejections per prover.')
