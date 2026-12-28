"""Rebuild concrete budgets and correction witnesses from independently supplied inputs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import build,call,assess,ask,message,evaluate,names
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def number(s):
    require(type(s) is str and re.fullmatch('0|[1-9][0-9]{0,5}',s),'Use unsigned decimal digits without leading zeroes')
    return int(s)

def parse(req):
    require(type(req) is str and req.isascii() and len(req)<=8192 and
            not re.search(r'[^ -~]',req),'Short ASCII requests only')
    z=req.split()
    require(len(z)==6 and z[0]=='audit','Expected audit, types, rechecks, additions, labels and lock bits')
    k,p,a=map(number,z[1:4])
    w=[] if z[4]=='-' else list(map(number,z[4].split(',')))
    l=[] if z[5]=='-' else list(map(number,z[5]))
    require(k<=136 and p<=320 and a<=320 and len(w)<=320,'Paired path takes up to 136 types and 320 rows or budget units per source')
    require(all(i<=k+1 for i in w),'Use 0 for conflicts and k+1 for compatible extras')
    require(len(l)==len(w) and all(i<2 for i in l),'Supply one lock bit per position')
    return k,p,a,w,l

def programs(d):return [build(d,i) for i in (0,3)]

def trial(progs,req):
    k,p,a,w,l=parse(req)
    req=' '.join(req.split())
    info=assess(k,p,a,w,l)
    queries=[req];answers=[message(info)]
    if 'plan' in info:
        y=info['plan']
        queries.append(ask(k,p,a,w,l,y))
        answers.append(evaluate(k,p,a,w,l,y))
        require(answers[-1].startswith('fits '),'Plan cannot work')
    for exe in progs:require(call(exe,queries)==answers,'Different reader')
    return dict(request=req,response=answers[0],**info)

def samples():
    return ['audit 4 2 0 1,1,2,0 1000','audit 4 1 1 1,1,2,0 1100',
            'audit 4 1 1 1,1,2,0 0001','audit 4 2 0 1,1,2,0 1100',
            'audit 4 0 2 1,1,2,0 0000','audit 4 1 0 1,1,2,0 0000',
            'audit 4 2 1 1,1,2,0 0000','audit 0 0 0 - -','audit 3 0 3 - -',
            'audit 1 3 0 0,0,0 000','audit 2 0 0 1,2 11','audit 0 0 0 0 1',
            'audit 6 1 0 1,2,3,4,4,6,2,7 00000000','audit 3 1 2 0,0,4,4 1111']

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
    for j,item in enumerate(rows):
        k,p,a,w,l=parse(item['request']);n=len(w)
        out.append('')
        table('raw'+str(j),w)
        table('frozen'+str(j),l,True)
        for key,length in [('bad',n),('missing',k),('locked',n)]:
            table(key+str(j),[x+1 in item[key] for x in range(length)],True)
        base=f'{k} {n} raw{j} frozen{j}'
        flag=str(bool(item['locked'])).lower()
        params=' '.join(map(str,[p,a,item['score'],item['free'],item['gaps'],len(item['bad']),len(item['missing'])]))
        sheet=f'{base} {params} {flag} bad{j} missing{j} locked{j}'
        proof(f'sheet_{j}',f'RecordClaim {sheet}',f'diagnose {sheet}'+refl*9)
        if item['locked']:
            decl='∀i j, ¬' if lean else 'forall i j, ~'
            proof(f'status_{j}',f'{decl}Allows {base} i j',f'impossible {base}'+refl)
        else:
            prices=' '.join(str(item[key]) for key in ['min_old','min_new','max_new','total'])
            proof(f'status_{j}',f'Price {base} {prices}',f'price {base} {prices}'+refl*5)
        if 'plan' in item:
            require(len(item['plan'])==n+item['used_new'],'Plan length')
            table('target'+str(j),item['plan'])
            ops=f"{base} {p} {a} {item['used_old']} {item['used_new']} target{j}"
            proof(f'plan_{j}',f'Plan {ops}',f'verifyPlan {ops}'+refl*8)
    return '\n'.join(out)+'\n'

def all_names(rows):
    result=['diagnose','price','impossible','verifyPlan']
    for j,row in enumerate(rows):
        result.extend([f'sheet_{j}',f'status_{j}'])
        if 'plan' in row:result.append(f'plan_{j}')
    return result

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
        def tweak(i,key,value):
            b=copy.deepcopy(rows[i])
            b[key]=value
            return b
        greedy=tweak(6,'plan',[1,4,2,3]);greedy.update(used_old=2,used_new=0)
        controls=[
          ('mark locked conflict feasible',tweak(2,'score',0),'diagnose'),
          ('same conflict count, wrong position',tweak(0,'bad',[1]),'diagnose'),
          ('same missing count, wrong labels',tweak(0,'missing',[2,3]),'diagnose'),
          ('count locked copies twice',tweak(1,'gaps',2),'diagnose'),
          ('wrong unlocked size',tweak(3,'free',3),'diagnose'),
          ('drop space only',tweak(3,'score',0),'diagnose'),
          ('pretend space is optional',tweak(1,'min_new',0),'price'),
          ('charge twice',tweak(1,'total',3),'price'),
          ('erase best endpoint',tweak(0,'max_new',0),'price'),
          ('same multiset, overwrite protected copy',tweak(0,'plan',[4,1,2,3]),'verifyPlan'),
          ('repeat one type',tweak(0,'plan',[1,3,2,3]),'verifyPlan'),
          ('change count',tweak(0,'used_old',1),'verifyPlan'),
          ('equally cheap but edits more originals',greedy,'verifyPlan')]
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
