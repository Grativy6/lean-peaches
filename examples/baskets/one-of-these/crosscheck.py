"""Certify every indispensable predecessor group, its width and a witness per member."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import permutations
import shutil,re
from check import build,call,query,active,schedules,facts,bits,ids,names,examine,minimal_groups,variants
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def parse(request):
    fields=request.split()
    def number(x):
        require(re.fullmatch(r'0|[1-9][0-9]?',x),'Only decimal positions')
        return int(x)
    require(4<=len(fields)<=9 and fields[0]=='groups','Expected groups t cap retained quotes (up to 5 quotes)')
    t,k=map(number,fields[1:3])
    require(t<=5 and k<=17,'Proof receipts use up to five lines and cap up to 17')
    words=fields[4:]
    require(all((t==0 and w=='-') or (t>0 and len(w)==t and set(w)<=set('01')) for w in words),'quote word')
    kept=tuple([] if fields[3]=='-' else [number(i)-1 for i in fields[3].split(',')])
    require(len(set(kept))==len(kept) and all(0<=i<len(words) for i in kept),'supply distinct valid retained IDs')
    return t,k,words,kept

def programs(d):return [build(d,o,'groups') for o in (0,3)]

def trials(progs,inputs):
    args=[parse(q) for q in inputs]
    a,b=(call(tool,inputs) for tool in progs)
    require(a==b,'group builds')
    requests=[];output=[];rows=[]
    for req,v,entry in zip(inputs,a,args,strict=True):
        t,k,words,kept=entry
        m=len(words)
        data=active(t,k,words)
        orders=set(schedules(data,m).get(bits(kept),[]))
        msg,all_groups=minimal_groups(data,m,set(kept),orders)
        require(msg==v,'group selection')
        bundles={i:[] for i in sorted(kept)} if orders else {}
        if orders:
            for i in bundles:
                for group in variants(m,set(kept)):
                    target=examine(data,m,set(kept),i,group,orders,all_groups)
                    requests.append(query(t,k,words,kept,'inspect',f'{i+1} '+names(group)))
                    output.append(target)
                    if not target.startswith('essential '):continue
                    _,order,_,*tests=target.split()
                    mask={int(p.split(':')[0])-1:int(p.split(':')[1]) for p in tests}
                    bundles[i].append((group,tuple(int(x)-1 for x in order.split(',')),mask))
        rows.append((req,v,bundles,len(orders)))
    if requests:
        for tool in progs:require(call(tool,requests)==output,'group witnesses')
    return rows

def samples():
    return ['groups 4 1 3,4 0111 1011 1100 0011 0110',
            'groups 4 1 1,2,3 0111 1011 1100 0011 0110',
            'groups 4 2 3,4 0111 1011 1100 0011 0110',
            'groups 2 1 1 00 01 10','groups 2 2 1 00 01 10',
            'groups 3 1 1 000 100 010 001','groups 3 2 1 000 100 010 001',
            'groups 3 1 1 000 011 101 110','groups 0 1 1 - - -',
            'groups 0 0 1,2 - -','groups 0 0 - -','groups 0 0 -',
            'groups 2 1 1 00 00 01 10']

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

    def grid(name,matrix):
        cells=array(flags(row) for row in matrix)
        out.append(f'def {name} (i x : Nat) : Bool := ({cells}[i]?.getD [])[x]?.getD false' if lean else
                   f'Definition {name} (i x : nat) : bool := nth x (nth i {cells} []) false.')
    def mask(q,n):return [q>>i&1 for i in range(n)]
    refl=' rfl' if lean else ' eq_refl'
    for j,(req,reply,bundles,hist) in enumerate(rows):
        t,k,words,kept=parse(req)
        m=len(words)
        out.append('')
        grid('raw'+str(j),[[v=='1' for v in word if v!='-'] for word in words])
        table('keep'+str(j),[i in kept for i in range(m)],True)
        base=f'{t} {k} {m} raw{j} keep{j}'
        kind,arg,*tail=reply.split()
        no=('¬' if lean else '~')+f'FinalOnly {base}'
        if kind=='extra':
            proof(f'report_{j}',no,f'no_sole {base} {int(arg)-1}'+
                  (' (by decide) rfl rfl' if lean else ' ltac:(lia) eq_refl eq_refl'))
        elif kind=='lost':
            test=mask(int(arg),t)
            i=next(i for i,w in enumerate(words) if all(not test[x] or w[x]=='0' for x in range(t)))
            table(f'absent{j}',test,True)
            proof(f'report_{j}',no,f'lost {base} absent{j} {i}'+
                  (' (by decide) (by decide) rfl rfl' if lean else ' ltac:(lia) ltac:(apply Nat.leb_le;reflexivity) eq_refl eq_refl'))
        else:
            w=int(arg)
            proof(f'report_{j}',f'FinalOnly {base}',f'reachable {base}'+refl)
            largest=None
            for i,rules in bundles.items():
                target=f'groups{j}_{i}'
                grid(target,[[x in group for x in range(m)] for group,_,_ in rules])
                form=f'{base} {w} {i} {len(rules)} {target}'
                call=(f'check_row report_{j} {w} {i} {len(rules)} {target} (by decide)' if lean else
                      f'check_row {base} report_{j} {w} {i} {len(rules)} {target} ltac:(lia)')
                proof(f'row_{j}_{i}',f'Row {form}',call+refl*2)
                for idx,(g,order,checks) in enumerate(rules):
                    key=f'{j}_{i}_{idx}'
                    if len(g)==w:largest=(i,idx)
                    table('rank'+key,[order.index(x) for x in range(m)])
                    rule=f'({target} {idx})'
                    if lean:
                        term=(f'example_rule (t:={t}) (k:={k}) (m:={m}) (d:=raw{j}) (f:=keep{j}) (i:={i}) (s:={rule}) '
                              f'⟨report_{j},by unfold ltN;decide,rfl⟩ (row_{j}_{i}.1 {idx} (by decide)).1 rank{key} rfl')
                    else:
                        term=(f'example_rule {base} {i} {rule} (conj report_{j} (@conj (ltN {i} {m}) (eqB (keep{j} {i}) lit) ltac:(unfold ltN;lia) eq_refl)) '
                              f'(proj1 (proj1 row_{j}_{i} {idx} ltac:(lia))) rank{key} eq_refl')
                    proof('foil_'+key,f'Example {base} {i} {rule} rank{key}',term)
                    for member,price in checks.items():
                        label=key+'_'+str(member)
                        table('test'+label,mask(price,t),True)
                        text=f'{base} {i} {rule} {member} test{label}'
                        proof('item_'+label,'PrivateTest '+text,'exhibit '+text+(' (by decide)' if lean else ' ltac:(lia)')+refl*2)
            if lean:
                out.append(f'theorem width_{j} : ∀p,ExactWidth {base} p ↔ {w}≤p := by')
                out.append(f'  apply minimum report_{j} {w}')
                out.append('  · intro i hi on s core')
                for i in range(m):
                    out.append('    cases i')
                    if i in kept:
                        out.append(f'    case zero => obtain ⟨_,_,_,l⟩ := row_{j}_{i}.2 s core;exact l')
                    else:out.append('    case zero => exact Bool.noConfusion (show false=true from on)')
                    out.append('    rename_i i')
                out.append('    omega')
                if largest:
                    i,b=largest
                    out.append(f'  · exact Or.inr ⟨{i},groups{j}_{i} {b},by decide,rfl,(row_{j}_{i}.1 {b} (by decide)).1,rfl⟩')
                else:out.append('  · exact Or.inl rfl')
            else:
                out.append(f'Theorem width_{j} : forall p,ExactWidth {base} p <-> {w}<=p.')
                out.append(f'Proof. apply (minimum {base} report_{j} {w}).')
                out.append('  - intros i hi on s core.')
                for i in range(m):
                    if i in kept:out.append(f'    destruct i as [|i];[destruct (proj2 row_{j}_{i} s core) as [q [a [e l]]];exact l|].')
                    else:out.append('    destruct i as [|i];[discriminate|].')
                out.append('    lia.')
                if largest:
                    i,b=largest
                    out.append(f'  - right. exists {i},(groups{j}_{i} {b}). split;[lia|]. split;[reflexivity|].')
                    out.append(f'    split;[exact (proj1 (proj1 row_{j}_{i} {b} ltac:(lia)))|reflexivity].')
                else:out.append('  - left. reflexivity.')
                out.append('Qed.')
    return '\n'.join(out)+'\n'

def all_names(rows):
    names=['reachable','no_sole','lost','check_row','minimum','example_rule','exhibit']
    for j,(_,response,bundles,_) in enumerate(rows):
        names.append(f'report_{j}')
        if not response.startswith('ok '):continue
        names.append(f'width_{j}')
        for i,groups in bundles.items():
            names.append(f'row_{j}_{i}')
            for u,(g,w,checks) in enumerate(groups):
                names.append(f'foil_{j}_{i}_{u}')
                names.extend(f'item_{j}_{i}_{u}_{x}' for x in checks)
    return names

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
    require(all(('adding thmDecl '+name) in out for name in names) and h==digest(nd),'lean4lean receipt')
    print('PASS Lean receipt in both readers',h,flush=True)
    run(d,'rocq','c','-q','Invoice.v')
    (d/'Detail.v').write_text('Require Invoice.\n'+''.join('Print Assumptions Invoice.'+k+'.\n' for k in names))
    proof=run(d,'rocq','c','-q','Detail.v')
    require(proof.count('Closed under the global context')==len(names) and 'Axioms:' not in proof,proof)
    run(d,'rocqchk','-silent','Invoice')
    print('PASS Rocq receipt and dependency check',digest(d/'Invoice.v'),flush=True)

if __name__=='__main__':
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        rows=trials(programs(d),samples())
        for req,v,groups,c in rows:print(req,'=>',v,'legal',c)
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        import copy
        a=rows[0]
        missing=copy.deepcopy(a);missing[2][3].pop()
        kept=copy.deepcopy(a);kept[2][3][0]=((0,2),*kept[2][3][0][1:])
        wrong=copy.deepcopy(a);wrong[2][3][0][2][0]=2
        bad_order=copy.deepcopy(a);bad_order[2][3][0]=((0,1),(0,1,2,3,4),bad_order[2][3][0][2])
        extra=copy.deepcopy(a);extra[2][3].append(((0,1,4),tuple(range(5)),{})); extra=(a[0],'ok 3 |',extra[2],a[3])
        controls=[
            ('missing one group, correct width',missing,'check_row'),
            ('include a retained member',kept,'check_row'),
            ('redundant group',extra,'check_row'),
            ('wrong private test',wrong,'exhibit'),
            ('wrong counterorder',bad_order,'example_rule'),
            ('shrink the width',(a[0],'ok 1 |',*a[2:]),'check_row')]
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
