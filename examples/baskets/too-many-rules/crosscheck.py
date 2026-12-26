"""Regenerate formal review receipts from exact comparison flags and a full test order."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import (build,call,active,names,greedy,expected,probe,literal,
                   sheet,comb)
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def number(s):
    require(type(s) is str and re.fullmatch('0|[1-9][0-9]?',s),'Use unsigned decimal integers without leading zeroes')
    return int(s)

def parse(request):
    require(request.isascii() and len(request)<=256,'Expected short ASCII request')
    parts=request.split()
    require(len(parts)==5 and parts[0]=='review','Expected review t cap blocks order')
    t,k=map(number,parts[1:3])
    require(t<=5 and k<=17,'At most 5 items and a cap at most 17 for small proof receipts')
    p=[] if parts[3]=='-' else [number(i)-1 for i in parts[3].split(',')]
    require(len(p)<=6 and all(0<=x<comb(t,min(t,k)) for x in p),'Up to 6 specialist positions. Choose valid block numbers.')
    w=[number(i)-1 for i in parts[4].split(',')]
    require(sorted(w)==list(range(len(p)+1)),'Every original position from 1 must be tested once')
    return t,k,p,w

def programs(d):return [build(d,i) for i in (0,3)]

def members(progs,fmt,w,pick,z,g):
    path=probe(len(w)-1,g)
    tasks=[f'missed {fmt} {names(w)} {pick}',f'page {fmt} {z}',f'rank {fmt} {names(g)}']
    answers=[f'global {z} members {names(g)}',f'members {names(g)} only {names(path)}',f'global {z}']
    for prog in progs:require(call(prog,tasks)==answers,'Disputed page disagreement')
    return dict(local=pick,global_id=z,members=list(g),probe=path)

def trial(progs,req,pick=None):
    t,k,p,w=parse(req)
    words=literal(t,k,p)
    targets=active(t,k,words)
    outcome=greedy(targets,w)=={0}
    reply,wrong=expected(t,k,p,w)
    require((not wrong)==outcome,'Literal review disagrees')
    for exe in progs:require(call(exe,[req])==[reply],'Review mismatch')
    _,q,_,miss,tag,arg,*_=reply.split()
    result=dict(request=' '.join(req.split()),reply=reply,total=int(q),missed=int(miss),
                ending=outcome,words=words,examples=[],cleared=None)
    if outcome:
        require(tag=='clear' and pick is None,'There is no missed rule to select')
        result['cleared']=int(arg)-1
    else:
        require(tag=='first' and (pick is None or number(pick)<len(wrong)),'Unavailable missed-rule index')
        for i in sorted({0} if pick is None else {0,number(pick)}):
            z,g=wrong[i]
            result['examples'].append(members(progs,sheet(t,k,p),w,i,z,g))
    return result

def samples():
    return [('review 3 1 1,2,3,1,2,3 3,1,2,4,5,6,7','2'),
            ('review 3 1 1,2,3,1,2,3 2,5,1,3,4,6,7',None),
            ('review 3 1 1,2,3,1,2,3 2,3,4,1,5,6,7',None),
            ('review 3 1 1,2,3,1,2,3 1,2,3,4,5,6,7','7'),
            ('review 3 2 3,2,1,1,2 2,3,5,1,4,6',None),
            ('review 2 1 1,2,1,2,2 2,1,3,4,5,6','2'),
            ('review 2 1 1,1 1,2,3',None),
            ('review 0 0 - 1',None),
            ('review 0 0 1,1 1,2,3','1'),
            ('review 2 0 1,1,1 3,4,2,1',None),
            ('review 2 3 1 1,2',None),
            ('review 4 2 1,3,2,6,4,5 1,2,3,4,5,6,7',None),
            ('review 5 2 10,7 1,2,3',None)]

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
        t,k,p,order=parse(item['request'])
        out.append('')
        m=len(p);n=comb(t,min(k,t))
        grid(f'raw{j}',[[v=='1' for v in w if v!='-'] for w in item['words']])
        table(f'block{j}',p)
        table(f'order{j}',order)
        table(f'time{j}',[order.index(i) for i in range(m+1)])
        base=f'{t} {k} {m} raw{j} block{j}'
        context=base+f' order{j} time{j}'
        proof(f'input_{j}',f'ContextOK {context}',f'capture {context}'+refl*2)
        data=f"{item['total']} {item['missed']} {str(item['ending']).lower()}"
        explicit='' if lean else context+' '
        proof(f'report_{j}',f'Review {base} time{j} {data}',f'totals {explicit}input_{j} {data}'+refl*3)
        if item['cleared'] is not None:
            b=item['cleared']
            stmt=(f'{b} < {n} ∧ ∀i,i<{m} → block{j} i={b} → time{j} (i+1)<time{j} 0' if lean else
                  f'{b} < {n} /\\ forall i,i<{m} -> block{j} i={b} -> time{j} (S i)<time{j} 0')
            proof(f'clear_{j}',stmt,f'complete {n} {m} block{j} time{j} {b}'+refl)
        for u,rule in enumerate(item['examples']):
            key=f'{j}_{u}'
            z=rule['global_id'];y=rule['local']
            table('pick'+key,[i-1 for i in rule['members']])
            table('group'+key,[i in rule['members'] for i in range(m+1)],True)
            table('probe'+key,rule['probe'])
            for label,selector,num in [('whole','AllRows',z),('part',f'(Late time{j})',y)]:
                addr=f'{n} {m} block{j} {selector}'
                proof(label+'_'+key,f'Page {addr} {num} group{key}',
                      f'address {addr} pick{key} group{key} {num}'+refl*2)
            extra='' if lean else f'{z} {y} group{key} '
            proof('dispute_'+key,f'Dispute {base} time{j} group{key} probe{key}',
                f'challenge {explicit}input_{j} {extra}whole_{key} part_{key} probe{key}'+refl)
    return '\n'.join(out)+'\n'

def all_names(rows):
    ans=['capture','totals','address','challenge','complete']
    for j,item in enumerate(rows):
        ans.extend([f'input_{j}',f'report_{j}'])
        if item['cleared'] is not None:ans.append(f'clear_{j}')
        for u in range(len(item['examples'])):ans.extend(f'{kind}_{j}_{u}' for kind in ('whole','part','dispute'))
    return ans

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
        for item in rows:print(item['request'],'=>',item['reply'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        a=rows[0]
        price=copy.deepcopy(a);price['total']-=1
        under=copy.deepcopy(a);under['missed']-=1
        lie=copy.deepcopy(a);lie['ending']=True
        offset=copy.deepcopy(a);offset['examples'][1]['local']=1
        idx=copy.deepcopy(a);idx['examples'][1]['global_id']=7
        moved=copy.deepcopy(a);moved['words'][1],moved['words'][2]=moved['words'][2],moved['words'][1]
        ordering=copy.deepcopy(a);ordering['examples'][0]['probe']=list(range(7))
        clear=copy.deepcopy(rows[1]);clear['cleared']=1
        controls=[('specialists swapped, same total',moved,'capture'),
                  ('one fewer line',price,'totals'),('understate missed rules',under,'totals'),
                  ('flip decision',lie,'totals'),('flip global ID',idx,'address'),
                  ('flip filtered ID',offset,'address'),('wrong challenge order',ordering,'challenge'),
                  ('wrong all-earlier block',clear,'complete')]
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
                require(loc and int(loc[1]) in lines and
                        ('mismatch' in msg.lower() if lean else 'expected to have type' in msg.lower()),msg[:750])
                print('REJECT',reason,p.name,digest(p))
        print('PASS',len(rows),'targets,',len(all_names(rows)),'audited declarations and',len(controls),'rejections per prover.')
