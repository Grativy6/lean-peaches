"""Regenerate the quote groups, exact product, copy counts, and a pair of redundant choices."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import (build,call,masks,ask,collect,counts,listing,cause,audit,lookup,
                   prior_query,prior_message)
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def number(s):
    require(type(s) is str and re.fullmatch('0|[1-9][0-9]{0,5}',s),'Use unsigned decimal digits without leading zeroes')
    return int(s)

def parse(req):
    require(req.isascii() and len(req)<=128,'Short ASCII requests only')
    z=req.split()
    require(2<=len(z)<=8 and z[0]=='audit','Expected audit m and up to six row masks')
    m=number(z[1]);d=list(map(number,z[2:]))
    require(m<=5 and all(s<1<<m for s in d),'The paired reader takes up to five rivals and a subset of them per row')
    return m,d

def programs(d):
    return [build(d,i) for i in (0,3)],build(d,3,'groups')

def trial(progs,req,choice=None):
    tools,old=progs
    m,d=parse(req)
    values,copies=counts(m,d)
    reason=cause(m,d)
    raw=audit(values,reason)
    for exe in tools:
        require(call(exe,[req,ask('list',m,d),ask('reason',m,d)])==
                [raw,listing(copies),reason],'Summary does not reproduce')
    if d:require(call(old,[prior_query(m,d)])==[prior_message(copies)],'Prior list of indispensable groups')
    ids,rows=lookup(m,d)
    paths={};pairs=[]
    def add(z):
        require(z in rows,'Selection ID out of range')
        out=rows[z]
        for exe in tools:require(call(exe,[ask('trace',m,d,z)])==[out],'Address lookup')
        _,_,_,picked,_,made,_,small,_,first,_,qty=out.split()
        word=[] if picked=='-' else [int(i) for i in picked.split(',')]
        paths[z]=dict(id=z,path=word,mask=int(made),reduced=int(small),
                      representative=int(first),multiplicity=int(qty))
        return paths[z]
    if reason.startswith('fork'):
        _,i,j,x,y,z,u,s,r=reason.split()
        a=add(int(z));b=add(int(u))
        require(a['mask']==int(s) and b['mask']==int(r),'Incorrect masks in witness')
        pairs.append([int(z),int(u)])
    if choice is not None:
        z=number(choice)
        a=add(z);u=a['representative'];b=add(u)
        require(u in ids[a['reduced']] and b['mask']==a['reduced'],'Companion')
        if z!=u and [z,u] not in pairs:pairs.append([z,u])
    return dict(request=' '.join(req.split()),response=raw,
        total=values[0],distinct=values[1],repeat=values[2],nonminimal=values[3],
        groups=[dict(mask=s,occurrences=v) for s,v in copies.items()],
        selected=None if choice is None else number(choice),paths=list(paths.values()),pairs=pairs)

def samples():
    return [('audit 5 19 12 22 24','29'),('audit 5 14 17 22 24','0'),
            ('audit 2 1 1','0'),('audit 2 3 1','1'),('audit 0 0',None),
            ('audit 0','0'),('audit 3 3 5 6','5'),('audit 4 3 12','3'),
            ('audit 4 1 2 4 8','0'),('audit 4 3 5 0',None),('audit 3 7 7 7','9'),
            ('audit 5 3 5 6 9 10 12','42')]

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
    def nat(x):
        return str(x) if x<4096 else f'({x//100} * 100 + {x%100})'
    for j,item in enumerate(rows):
        m,d=parse(item['request']);n=len(d)
        out.append('')
        grid('raw'+str(j),[mask(s,m) for s in d])
        k=len(item['groups'])
        grid('lines'+str(j),[mask(b['mask'],m) for b in item['groups']])
        table('copies'+str(j),[nat(b['occurrences']) for b in item['groups']])
        args=f'{n} {m} raw{j}';full=args+f' {k} lines{j} copies{j}'
        check=' (by decide +kernel)' if lean else ' ltac:(vm_compute;reflexivity)'
        proof(f'list_{j}',f'ReceiptRows {full}',f'checkRows {full}'+check)
        costs=' '.join(nat(item[q]) for q in ('total','repeat','nonminimal'))
        explicit='' if lean else full+' '
        proof(f'cost_{j}',f'Audit {full} {costs}',f'account {explicit}list_{j} {costs}'+refl*3)
        proof(f'ledger_{j}',f'SeparateLines {args} {k} lines{j}',f'partition {explicit}list_{j}')
        serial={}
        for i,entry in enumerate(item['paths']):
            key=f'{j}_{i}';z=entry['id'];serial[z]=(key,entry['mask'])
            table('path'+key,[r-1 for r in entry['path']])
            table('group'+key,mask(entry['mask'],m),True)
            join='∧' if lean else '/\\'
            term=f'Produces {args} group{key} path{key} {join} Serial {args} path{key}={nat(z)}'
            proof(f'route_{key}',term,f'decoded {args} path{key} group{key} {nat(z)}'+refl*2)
        for k,(z,u) in enumerate(item['pairs']):
            f,s=serial[z];g,b=serial[u]
            flag=str(s==b).lower()
            expr=f'group{f} group{g} {nat(z)} {nat(u)}'
            explicit='' if lean else f'{args} path{f} path{g} {expr} '
            proof(f'witness_{j}_{k}',f'Overlap {args} {expr} {flag}',
                f'comparePaths {explicit}route_{f} route_{g} {flag}'+refl*3)
    return '\n'.join(out)+'\n'

def all_names(rows):
    result=['checkRows','account','decoded','comparePaths','partition']
    for j,row in enumerate(rows):
        result.extend([f'list_{j}',f'cost_{j}',f'ledger_{j}'])
        result.extend(f'route_{j}_{k}' for k in range(len(row['paths'])))
        result.extend(f'witness_{j}_{k}' for k in range(len(row['pairs'])))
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
        missing=copy.deepcopy(a);missing['groups'].pop()
        double=copy.deepcopy(a);double['groups'].append(double['groups'][0])
        swap=copy.deepcopy(a);swap['groups'][0]['occurrences']=2;swap['groups'][1]['occurrences']=1
        total=copy.deepcopy(a);total['total']=35
        partition=copy.deepcopy(a);partition['repeat']+=1;partition['nonminimal']-=1
        path=copy.deepcopy(a);path['paths'][2]['path']=[5,3,3,5]
        flag=copy.deepcopy(a);flag['paths'][2]['mask']=21
        self_pair=copy.deepcopy(a);self_pair['pairs'][0]=[0,0]
        reverse=copy.deepcopy(a);reverse['pairs'][0]=[12,0]
        controls=[('missing group',missing,'checkRows'),('duplicate essential group',double,'checkRows'),
           ('swap frequencies, preserve total',swap,'checkRows'),('change price',total,'account'),
           ('move one unit from waste to repeats',partition,'account'),('same union, wrong tuple',path,'decoded'),
           ('wrong union',flag,'decoded'),('same selection twice',self_pair,'comparePaths'),
           ('reverse strict inclusion',reverse,'comparePaths')]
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
