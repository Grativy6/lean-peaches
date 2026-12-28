"""Regenerate a batch's incidence table, minimal interactions, prices and explicit examples."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import build,call,ask,schedules,batches,bits,order_for,names,review,step,listing,detail
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def number(s):
    require(type(s) is str and re.fullmatch('0|[1-9][0-9]{0,5}',s),'Use unsigned decimal digits without leading zeroes')
    return int(s)

def parse(req):
    require(type(req) is str and req.isascii() and len(req)<=128 and
            not re.search(r'[^ -~]',req),'Short ASCII requests only')
    z=req.split()
    require(3<=len(z)<=11 and z[0]=='impact','Expected impact, rival count, batch and up to eight rule masks')
    m,t,*d=map(number,z[1:])
    require(m<=5 and all(u<1<<m for u in d),'Up to five rivals and a subset of them per rule')
    require(t<1<<len(d),'Delete only listed rules')
    return m,d,t

def programs(d):return [build(d,i) for i in (0,3)]

def trial(progs,req,choice=None):
    m,d,t=parse(req)
    req=' '.join(req.split())
    rows=batches(len(d),schedules(m,d))
    bill=rows[t]
    requests=[req,ask('find',m,d,t)]
    answers=[detail(m,d,t,bill),listing(bill)]
    paths=[]
    def include(name,w):
        u,f=review(d,w)
        paths.append(dict(role=name,order=w,clock=[w.index(x) for x in range(m+1)],
                          waiting=u,failed=f,before=f==0,after=f&~t==0,extra=f&~t==0 and f.bit_count()>1))
        requests.append(ask('order',m,d,t,names(w)))
        answers.append(step(d,t,w))
    if bill['candidates']:
        a=bill['candidates'][0]
        u=0
        for i in bits(a):u|=d[i]
        include('first listed interaction',order_for(m,u))
        require(paths[0]['failed']==a and paths[0]['extra'],'missing witness')
    if choice is not None:
        require(type(choice) is str and len(choice)<=24,'Short order required')
        w=[number(x)-1 for x in choice.split(',')]
        require(sorted(w)==list(range(m+1)),'Use every position, starting from one, once')
        include('chosen',w)
    for exe in progs:require(call(exe,requests)==answers,'Different Rust verdict')
    return dict(request=req,response=answers[0],examples=paths,**bill)

def samples():
    return [('impact 3 7 3 5 6','2,1,4,3'),
            ('impact 3 3 3 5 6','1,3,4,2'),
            ('impact 5 15 10 13 20 24','5,1,2,3,4,6'),
            ('impact 5 31 11 13 18 20 24','2,3,4,5,6,1'),
            ('impact 3 7 1 2 4','4,1,2,3'),
            ('impact 1 3 1 1',None),('impact 0 0','1'),('impact 0 1 0','1'),
            ('impact 4 15 7 11 13 14','1,2,3,4,5'),('impact 2 3 1 3 2','1,2,3'),
            ('impact 0 7 0 0 0',None),('impact 5 255 1 2 4 8 16 3 5 6',None)]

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
    def grid(name,matrix):
        cells=array(flags(row) for row in matrix)
        out.append(f'def {name} (i x : Nat) : Bool := ({cells}[i]?.getD [])[x]?.getD false' if lean else
                   f'Definition {name} (i x : nat) : bool := nth x (nth i {cells} []) false.')
    def mask(q,n):return [q>>i&1 for i in range(n)]
    refl=' rfl' if lean else ' eq_refl'
    for j,item in enumerate(rows):
        m,d,t=parse(item['request']);k=len(d)
        out.append('')
        grid('lines'+str(j),[mask(u,m) for u in d])
        table('cut'+str(j),mask(t,k),True)
        grid('roots'+str(j),[mask(u,k) for u in item['candidates']])
        z=len(item['candidates'])
        a=f'{k} {m} lines{j} cut{j}'
        qs=' '.join(str(item[x]) for x in ('was','singles','extra','now'))
        proof(f'price_{j}',f'PriceClaim {a} {qs}',f'certifyPrice {a} {qs}'+refl*5)
        h=f'{a} {z} roots{j}'
        proof(f'list_{j}',f'TableClaim {h}',f'certifyTable {h}'+refl*2)
        if item['kind']=='first':
            proof(f'class_{j}',f'First {a}',f'firstHere {a}'+refl)
        elif item['kind']=='additive':
            p='' if lean else f"{a} {item['was']} {item['singles']} {item['now']} "
            proof(f'class_{j}',f'Additive {a}',f'noSurprise {p}price_{j}')
        else:
            p='' if lean else f'{a} {max(0,z-1)} roots{j} '
            join,neg=(' ∧ ','¬') if lean else (' /\\ ','~')
            cap=f'{k} {m} lines{j} (roots{j} 0)'
            stmt=join.join([f'First {cap}',f'Proper {k} (roots{j} 0) cut{j}',f'Interaction {a}',neg+f'First {a}'])
            proof(f'class_{j}',stmt,f'earlier {p}list_{j}'+refl)
        for i,p in enumerate(item['examples']):
            key=f'{j}_{i}'
            table('word'+key,p['order'])
            table('clock'+key,p['clock'])
            table('late'+key,mask(p['waiting'],m),True)
            table('failed'+key,mask(p['failed'],k),True)
            answer=' '.join(str(p[s]).lower() for s in ('before','after','extra'))
            e=f'{a} word{key} clock{key} late{key} failed{key} {answer}'
            proof(f'path_{key}',f'CaseClaim {e}',f'certifyCase {e}'+refl*6)
    return '\n'.join(out)+'\n'

def all_names(rows):
    result=['certifyPrice','certifyTable','certifyCase','noSurprise','firstHere','earlier']
    for j,row in enumerate(rows):
        result.extend([f'price_{j}',f'list_{j}',f'class_{j}'])
        result.extend(f'path_{j}_{k}' for k in range(len(row['examples'])))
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
        rows=[trial(progs,*s) for s in samples()]
        for item in rows:print(item['request'],'=>',item['response'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        a=rows[0]
        def tweak(key,value,i=None):
            b=copy.deepcopy(a)
            r=b if i is None else b['examples'][i]
            r[key]=value
            return b
        other=copy.deepcopy(rows[2]);other['candidates'].pop()
        double=copy.deepcopy(rows[2]);double['candidates'].append(double['candidates'][0])
        false_root=copy.deepcopy(rows[2]);false_root['candidates']=[15]
        swapped=copy.deepcopy(a);swapped['singles']+=1;swapped['extra']-=1
        controls=[
            ('drop a minimal case',other,'certifyTable'),
            ('duplicate a minimal case',double,'certifyTable'),
            ('report a superset instead of the first',false_root,'certifyTable'),
            ('same total wrong components',swapped,'certifyPrice'),
            ('wrong final count',tweak('now',23),'certifyPrice'),
            ('claim additive',tweak('kind','additive'),'noSurprise'),
            ('wrong failing lines',tweak('failed',3,0),'certifyCase'),
            ('repeat quote',tweak('order',[0,1,2,2],0),'certifyCase'),
            ('wrong waiting set',tweak('waiting',1,0),'certifyCase'),
            ('single is extra',tweak('extra',True,1),'certifyCase'),
            ('wrong first verdict',tweak('before',True,0),'certifyCase'),
            ('wrong last verdict',tweak('after',False,0),'certifyCase')]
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
