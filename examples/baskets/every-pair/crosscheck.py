"""Check a proposed list against all necessary pairwise precedences and complete alternatives."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import permutations
import shutil,re
from check import build,call,query,active,schedules,facts,assess,bits,names
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def parse(request):
    fields=request.split()
    def number(x):
        require(re.fullmatch(r'0|[1-9][0-9]?',x),'Only decimal positions')
        return int(x)
    require(4<=len(fields)<=9 and fields[0]=='pairs','Expected pairs t cap retained quotes (up to 5 quotes)')
    t,k=map(number,fields[1:3])
    require(t<=5 and k<=17,'Proof receipts use up to five lines and cap up to 17')
    words=fields[4:]
    require(all((t==0 and w=='-') or (t>0 and len(w)==t and set(w)<=set('01')) for w in words),'quote word')
    kept=tuple([] if fields[3]=='-' else [number(i)-1 for i in fields[3].split(',')])
    require(len(set(kept))==len(kept) and all(0<=i<len(words) for i in kept),'supply distinct valid retained IDs')
    return t,k,words,kept

def programs(d):return [build(d,o,'pairs') for o in (0,3)]

def trials(progs,inputs):
    args=[parse(line) for line in inputs]
    a,b=(call(tool,inputs) for tool in progs)
    require(a==b,'Rust builds')
    out=[]
    for line,data,reply in zip(inputs,args,a,strict=True):
        t,k,words,kept=data
        m=len(words)
        tests=active(t,k,words)
        orders=set(schedules(tests,m).get(bits(kept),[]))
        expected,need,choices=facts(tests,m,set(kept),orders)
        require(reply==expected,'pairs disagree with complete histories')
        pairs=0
        if orders:
            requests=[];answers=[]
            for i,rivals in choices.items():
                requests.append(query(t,k,words,kept,'reasons',i+1))
                answers.append('reasons '+' '.join(f'{a}:{v}' for a,v in rivals.items()))
            for w in permutations(range(m)):
                kind=assess(set(kept),need,choices,w)
                require((kind=='works')==(w in orders),'alternatives')
                pairs+=int(not kind.startswith('pair '))
                requests.append(query(t,k,words,kept,'order',names(w)))
                answers.append(kind)
            for tool in progs:require(call(tool,requests)==answers,'alternatives or order test')
        out.append((line,reply,need,choices,len(orders),pairs))
    return out

def samples():
    return ['pairs 4 1 3,4 0111 1011 1100 0011 0110','pairs 4 1 1,2,3 0111 1011 1100 0011 0110',
            'pairs 4 1 2,3,5 0111 1011 1100 0011 0110','pairs 4 2 3,4 0111 1011 1100 0011 0110',
            'pairs 2 1 1 00 01 10','pairs 2 2 1 00 01 10',
            'pairs 3 2 1 000 100 010 001','pairs 3 2 1 000 100 010',
            'pairs 0 0 -','pairs 0 0 1,2 - -','pairs 0 1 - -','pairs 2 0 2 11 11 00',
            'pairs 2 1 3,4 01 10 00 11','pairs 1 1 1 0 1 1']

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
    for j,(req,reply,need,choices,hist,paired) in enumerate(rows):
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
            grid('matrix'+str(j),[[v in need[i] for v in range(m)] for i in range(m)])
            form=base+f' matrix{j} '+str(kind=='exact').lower()
            proof(f'report_{j}',f'Report {form}',f'report {form}'+refl*3)
            if kind=='gap':
                i=int(arg)-1
                order=[int(v)-1 for v in tail[0].split(',')]
                table('rank'+str(j),[order.index(u) for u in range(m)])
                term=(f'foil report_{j} {i} rank{j} (by decide)' if lean else
                      f'foil {base} matrix{j} report_{j} {i} rank{j} ltac:(lia)')
                proof(f'foil_{j}',f'Foil {base} {i} rank{j}',term+refl*3)
            for i,alts in sorted(choices.items()):
                nm=f'sets{j}_{i}'
                grid(nm,[mask(v,m) for v in alts])
                form=base+f' {i} {len(alts)} {nm}'
                proof(f'choices_{j}_{i}',f'Patterns {form}',f'patterns {form}'+refl*2)
                for q,price in enumerate(alts.values()):
                    label=f'test{j}_{i}_{q}'
                    table(label,mask(price,t),True)
                    fact=f'Alone {base} {i} {label}'+(' ∧ ' if lean else ' /\\ ')
                    if lean:fact+=f'(∀x,x<{m} → ({nm} {q} x=true ↔ {i}≠x ∧ Accept {t} raw{j} x {label}))'
                    else:fact+=f'(forall x,x<{m} -> ({nm} {q} x=true <-> {i}<>x /\\ Accept {t} raw{j} x {label}))'
                    proof(f'witness_{j}_{i}_{q}',fact,f'example_set {base} {i} {label} ({nm} {q})'+refl)
    return '\n'.join(out)+'\n'

def all_names(rows):
    names=['report','foil','no_sole','lost','patterns','example_set']
    for j,(_,reply,_,choices,_,_) in enumerate(rows):
        names.append(f'report_{j}')
        if reply.startswith('gap '):names.append(f'foil_{j}')
        for i,options in choices.items():
            names.append(f'choices_{j}_{i}')
            names.extend(f'witness_{j}_{i}_{q}' for q in range(len(options)))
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
        for req,result,p,r,g,count in rows:print(req,'=>',result,'legal',g,'pair-compatible',count if g else 'n/a')
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        import copy
        a,b=rows[0],rows[1]
        missing=copy.deepcopy(a);del missing[3][3][17]
        wrong=copy.deepcopy(a);wrong[3][3][2]=1
        extra=copy.deepcopy(a);extra[3][3][19]=2
        false=copy.deepcopy(a);false[2][3].add(1)
        gone=copy.deepcopy(b);gone[2][0].remove(4)
        controls=[
            ('discard one alternative',missing,'patterns'),
            ('change a supporting item',wrong,'example_set'),
            ('add a redundant alternative',extra,'patterns'),
            ('assert a false pair',false,'report'),
            ('omit one forced pair',gone,'report'),
            ('endorse an incomplete rule',(a[0],'exact |',*a[2:]),'report'),
            ('substitute a legal order',(a[0],a[1].replace('4,1,2,5,3','1,5,4,2,3'),*a[2:]),'foil')]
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
        print('PASS',len(rows),'target results,',len(all_names(rows)),'audited declarations and',len(controls),'rejections per system.')
