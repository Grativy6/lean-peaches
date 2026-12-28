"""Check a single edit against direct schedules, two builds and both proof systems."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from itertools import permutations
from check import build,call,ask,case,detail,ledger,outcome,names,tag,trail
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def number(s):
    require(type(s) is str and re.fullmatch('0|[1-9][0-9]{0,5}',s),'Use unsigned decimal digits without leading zeroes')
    return int(s)

def parse(req):
    require(type(req) is str and req.isascii() and len(req)<=128 and
            not re.search(r'[^ -~]',req),'Short ASCII requests only')
    z=req.split()
    require(4<=len(z)<=10 and z[0]=='price','Expected price m group removed and up to six row masks')
    m,s,j,*d=map(number,z[1:])
    require(m<=5 and all(u<1<<m for u in [s,*d]),'Up to five rivals and a subset of them per row')
    require(j<=m and s&tag(j)==tag(j),'Remove a member of the group or use 0 for the whole line')
    return m,d,s,j

def programs(d):
    return [build(d,i) for i in (0,3)]

def trial(progs,req,choice=None):
    m,d,s,j=parse(req)
    req=' '.join(req.split())
    data=ledger(m,d)
    require(s in data[1],'Choose an indispensable group')
    result=case(m,s,j,data)
    price=0
    for w in permutations(range(m+1)):
        u,old,new=outcome(m,d,data[1],s,j,w)
        require((old!=new)==(u in data[2][s,j]),'Changed orders do not match')
        price+=int(old!=new)
    require(result['price']==price,'Literal count')
    requests=[req];answers=[detail(result)]
    paths=[]
    def include(name,w):
        u,old,new=outcome(m,d,data[1],s,j,w)
        if name!='chosen':require(old!=new,'Witness unchanged')
        paths.append(dict(role=name,order=w,clock=[w.index(i) for i in range(m+1)],
                          waiting=u,before=old,after=new))
        requests.append(ask('order',m,d,s,j,names(w)))
        answers.append(f'waiting {u} before {int(old)} after {int(new)}')
    include('base',result.pop('order'))
    if result['extra']:include('extension',trail(m,result['base']|tag(result['extra'])))
    if choice is not None:
        require(type(choice) is str and len(choice)<=24,'Short order required')
        w=[number(x)-1 for x in choice.split(',')]
        require(sorted(w)==list(range(m+1)),'Use every position, starting from one, once')
        include('chosen',w)
    for exe in progs:require(call(exe,requests)==answers,'Different Rust verdict')
    require(paths[0]['waiting']==result['base'],'Waiting set')
    return dict(request=req,response=answers[0],examples=paths,**result)

def samples():
    return [('price 5 20 0 19 12 22 24','5,1,2,3,4,6'),
            ('price 5 20 5 19 12 22 24','1,2,3,4,5,6'),
            ('price 5 20 0 14 17 22 24','2,3,4,5,6,1'),
            ('price 5 20 5 14 17 22 24','6,2,3,5,1,4'),
            ('price 5 13 0 19 12 22 24',None),
            ('price 5 13 1 19 12 22 24',None),
            ('price 3 3 0 3 5 6','4,1,2,3'),
            ('price 4 5 0 3 12',None),('price 4 5 3 3 12',None),
            ('price 1 1 1 1','2,1'),('price 0 0 0','1'),
            ('price 5 7 2 1 2 4 3 6 7',None)]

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
        m,d,s,t=parse(item['request']);n=len(d)
        out.append('')
        grid('raw'+str(j),[mask(s,m) for s in d])
        table('rule'+str(j),mask(s,m),True)
        a=f'{n} {m} raw{j} rule{j} {max(0,t-1)} {str(t>0).lower()}'
        explicit='' if lean else a+' '
        proof(f'rule_{j}',f'ValidEdit {a}',f'valid {a}'+refl*2)
        qs=f"{item['price']} {item['floor']}"
        head=f'{explicit}rule_{j}'
        proof(f'price_{j}',f'PriceReceipt {a} {qs}',f'totals {head} {qs}'+refl*2)
        b=f"(Base rule{j} {max(0,t-1)} {str(t>0).lower()})"
        if not item['extra']:
            h='' if lean else f'{a} {qs} '
            proof(f'edge_{j}',f'NoExtra {a}',f'isolated {h}price_{j}'+refl)
        else:
            e=item['extra']-1
            join=' ∧ ' if lean else ' /\\ '
            stmt=join.join([f'{e} < {m}',f'{b} {e}=false',f'Flips {a} (Enlarge {b} {e})=true'])
            proof(f'edge_{j}',stmt,f'neighbor {head} {e}'+refl*3)
        for k,p in enumerate(item['examples']):
            key=f'{j}_{k}'
            table('word'+key,p['order'])
            table('clock'+key,p['clock'])
            table('late'+key,mask(p['waiting'],m),True)
            e=f"word{key} clock{key} late{key} {str(p['before']).lower()} {str(p['after']).lower()}"
            proof(f'path_{key}',f'RecordEdit {a} {e}',f'verdict {head} {e}'+refl*4)
        proof(f'base_{j}',f'EqualOn {m} late{j}_0 {b}',f'least {head} late{j}_0'+refl)
    return '\n'.join(out)+'\n'

def all_names(rows):
    result=['valid','totals','verdict','neighbor','least','isolated']
    for j,row in enumerate(rows):
        result.extend([f'rule_{j}',f'price_{j}',f'edge_{j}',f'base_{j}'])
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
        controls=[
            ('superset as rule',tweak('request','price 5 21 0 19 12 22 24'),'valid'),
            ('change price',tweak('price',59),'totals'),
            ('change floor',tweak('floor',24),'totals'),
            ('claim sharpness',tweak('extra',0),'isolated'),
            ('claim extra D',tweak('extra',4),'neighbor'),
            ('repeat quote',tweak('order',[1,2,4,0,3,3],0),'verdict'),
            ('wrong inverse clock',tweak('clock',[3,0,1,4,5,2],0),'verdict'),
            ('change waiting set',tweak('waiting',24,0),'verdict'),
            ('wrong initial verdict',tweak('before',True,2),'verdict'),
            ('wrong edited verdict',tweak('after',False,2),'verdict'),
            ('label larger example as minimum',tweak('examples',a['examples'][1:]),'least')]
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
