"""Prove complementary factors for a log and the effect of a neighboring swap."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import permutations
import shutil,re
from check import build,call,query,active,direct,compare,alternative,greedy,names
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def parse(request):
    fields=request.split()
    def number(x):
        require(re.fullmatch(r'0|[1-9][0-9]?',x),'Only decimal positions')
        return int(x)
    require(4<=len(fields) and fields[0] in ('swap','count'),'Expected count t cap omitted-in-order quotes (up to 6 quotes)')
    t,k=map(number,fields[1:3])
    require(t<=5 and k<=17,'Proof receipts use up to five lines and cap up to 17')
    p=None
    if fields[0]=='swap':
        require(len(fields)>=5,'supply a swap position')
        p=number(fields[4])-1
    words=fields[4 if p is None else 5:]
    require(len(words)<=6,'up to six quotes for proof receipts')
    require(all((t==0 and w=='-') or (t>0 and len(w)==t and set(w)<=set('01')) for w in words),'quote word')
    drops=tuple([] if fields[3]=='-' else [number(i)-1 for i in fields[3].split(',')])
    require(len(set(drops))==len(drops) and all(0<=i<len(words) for i in drops),'supply distinct valid omission indices')
    require(p is None or 0<=p<len(drops)-1,'choose an adjacent pair in the log')
    return t,k,words,drops,p

def programs(d):
    return [[build(d,i,f) for i in (0,3)] for f in ('choices','route')]

def trials(progs,inputs):
    items=[parse(line) for line in inputs]
    left,right=(call(tool,inputs) for tool in progs[0])
    require(left==right,'two factor builds')
    out=[];ordinary=[];expected=[]
    for req,args,actual in zip(inputs,items,left,strict=True):
        t,k,words,drops,p=args
        tests=active(t,k,words)
        logs=[drops] if p is None else [drops,alternative(drops,p)]
        plans=[direct(tests,len(words),u) for u in logs]
        answer=plans[0][0] if p is None else compare(*plans,p)
        require(answer==actual,'factor or swap disagreement')
        for u,(v,s,_,_,_) in zip(logs,plans,strict=True):
            ordinary.append(query(t,k,words,u))
            expected.append(s)
            count=0
            for w in permutations(range(len(words))):
                survivors=greedy(tests,w)
                if tuple(i for i in w if i not in survivors)==u:count+=1
            require((int(v.split()[1]) if v.startswith('ok ') else 0)==count,'literal histories')
        out.append((req,actual,plans))
    for tool in progs[1]:require(call(tool,ordinary)==expected,'release reader disagreement')
    return out

def samples():
    return ['swap 4 1 4,5 1 0111 1011 1100 0011 0110',
            'swap 4 1 1,2,5 2 0111 1011 1100 0011 0110',
            'swap 4 2 4,5 1 0111 1011 1100 0011 0110',
            'swap 4 1 1,2 1 0011 0101 0110 1001',
            'swap 3 1 1,2 1 000 111 011 101 110',
            'swap 3 1 2,1 1 000 111 011 101 110',
            'swap 2 1 1,2,3 1 01 10 00 01 10',
            'swap 0 0 2,1 1 - - -','count 0 0 -','count 1 1 - 0 1',
            'count 4 2 - 0011 0101 0110 1001 1010 1100']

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
    for j,(req,reply,plans) in enumerate(rows):
        t,k,words,drops,p=parse(req)
        m,b=len(words),len(drops)
        n=m-b
        matrix=array(flags(c=='1' for c in w if c!='-') for w in words)
        out.append('')
        out.append(f'def raw{j} (i x : Nat) : Bool := ({matrix}[i]?.getD [])[x]?.getD false' if lean else
                   f'Definition raw{j} (i x : nat) : bool := nth x (nth i {matrix} []) false.')
        logs=[drops] if p is None else [drops,alternative(drops,p)]
        prefix=f'{t} {k} {b} {n} raw{j}'
        labels=[]
        for side,(log,plan) in enumerate(zip(logs,plans,strict=True)):
            idx=f'{j}_{side}'
            result,ref,waits,rates,masks=plan
            kind,num,*_=result.split()
            order=list(log)+([x for x,h,v in waits] if kind=='ok' else [i for i in range(m) if i not in log])
            labels.append(order)
            table('label'+idx,order)
            form=prefix+f' label{idx}'
            if kind=='ok':
                table('wait'+idx,[h for x,h,v in waits])
                table('free'+idx,rates)
                table('slots'+idx,[b+i+1-h for i,(x,h,v) in enumerate(waits)])
                form+=f' wait{idx} {num} free{idx} slots{idx}'
                proof(f'report_{idx}',f'Measured {form}',f'measured {form}'+(' rfl' if lean else ' eq_refl')*5)
                bits=array(flags(code>>i&1 for i in range(m)) for code in masks)
                out.append(f'def marks{idx} (i x : Nat) : Bool := ({bits}[i]?.getD [])[x]?.getD false' if lean else
                           f'Definition marks{idx} (i x : nat) : bool := nth x (nth i {bits} []) false.')
                fact=prefix+f' label{idx} marks{idx}'
                proof(f'rows_{idx}',f'RemovableRows {fact}',f'membership {fact}'+(' rfl rfl' if lean else ' eq_refl eq_refl'))
            elif kind=='extra':
                i=order.index(int(num)-1)
                proof(f'report_{idx}',f'Impossible {form}',f'redundant {form} {i}'+
                      (' rfl (by decide) (by decide) rfl' if lean else ' eq_refl ltac:(lia) ltac:(lia) eq_refl'))
            else:
                mask=int(num)
                table('test'+idx,[mask>>v&1 for v in range(t)],True)
                i=next(i for i,q in enumerate(order) if not any(bit=='1' and mask>>x&1 for x,bit in enumerate(words[q])))
                proof(f'report_{idx}',f'Impossible {form}',f'missing {form} test{idx} {i}'+
                      (' rfl (by decide) (by decide) rfl rfl' if lean else
                       ' eq_refl ltac:(lia) ltac:(apply Nat.leb_le;reflexivity) eq_refl eq_refl'))
        if p is not None and reply.startswith('ok '):
            first,last=[s[0].split()[1] for s in plans]
            a,bid=f'{j}_0',f'{j}_1'
            table('link'+str(j),[labels[0].index(i) for i in labels[1]])
            statement=f'Edge {b} {n} {p} raw{j} label{a} label{bid} link{j} free{a} free{bid}'
            statement+=(' ∧ ' if lean else ' /\\ ')+f'{first} * free{a} {p+1} = {last} * free{bid} {p+1}'
            term='edge '
            if not lean:
                term+=prefix+f' label{a} label{bid} wait{a} wait{bid} free{a} free{bid} slots{a} slots{bid} {first} {last} '
            term+=f'report_{a} report_{bid} {p} link{j}'
            term+=(' (by decide) rfl rfl rfl' if lean else ' ltac:(lia) eq_refl eq_refl eq_refl')
            proof(f'pair_{j}',statement,term)
    return '\n'.join(out)+'\n'

def all_names(rows):
    return ['measured','edge','missing','redundant','membership']+[
            label for i,(_,res,plans) in enumerate(rows) for label in
            [f'report_{i}_{s}' for s in range(len(plans))]+
              ([f'rows_{i}_{s}' for s in range(len(plans))] if res.startswith('ok ') else [])+
              ([f'pair_{i}'] if len(plans)==2 and res.startswith('ok ') else [])]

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

def replay(d,files,rows):
    # Always compile freshly constructed proof terms, even during a comparison.
    for name in ('Invoice.lean','Invoice.v'):(d/name).write_bytes(files[name])
    run(d,'lean','-j2','-DwarningAsError=true','-o','Invoice.olean','Invoice.lean')
    names=all_names(rows)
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
        for req,result,_ in rows:print(req,'=>',result)
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        q,result,plans=rows[0]
        def changed(num=None,rates=None,waits=None,ids=None):
            msg,ref,old,v,mask=plans[0]
            if num is not None:msg='ok '+str(num)
            t,k,words,drops,_=parse(q)
            return (query(t,k,words,drops),msg,[(msg,ref,waits or old,rates or v,ids or mask)])
        controls=[
            ('changed count',changed(num=16)),
            ('same product, wrong prefix counts',changed(rates=[2,4])),
            ('wrong second count',changed(rates=[4,3])),
            ('stale waits',changed(waits=plans[1][2])),
            ('duplicate label',changed(waits=[(0,2,1),(0,1,2),(2,0,4)])),
            ('same sizes but replace E by B after D',changed(ids=[27,3])),
            ('wrong neighboring exchange',(q,result,plans))]
        for reason,entry in controls:
            for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                             (False,['rocq','c','-q','Wrong.v'])]:
                p=d/cmd[-1]
                body=render([entry],lean)
                if reason=='wrong neighboring exchange':
                    sep=', ' if lean else ';'
                    old='['+sep.join('10234')+']'
                    require(body.count(old)==1,'unique link')
                    body=body.replace(old,'['+sep.join('01234')+']')
                p.write_text(body,encoding='utf8',newline='\n')
                msg=run(d,*cmd,error=True)
                loc=re.search(r'Wrong\.lean:(\d+):' if lean else r'Wrong\.v", line (\d+),',msg)
                proof='edge' if reason=='wrong neighboring exchange' else ('membership' if reason.startswith('same sizes') or reason=='duplicate label' else 'measured')
                errors=[i for i,s in enumerate(p.read_text().splitlines(),1)
                        if (('exact '+proof+' ') if lean else ('exact ('+proof+' ')) in s]
                require(loc and (int(loc[1]) in errors or (reason=='duplicate label' and 'measured ' in p.read_text().splitlines()[int(loc[1])-1])) and
                        ('mismatch' in msg.lower() if lean else 'expected to have type' in msg.lower()),msg[:750])
                print('REJECT',reason,p.name,digest(p))
        print('PASS',sum(len(a) for _,_,a in rows),'inventories,',sum(len(a)==2 and v.startswith('ok ') for _,v,a in rows),'exchange claims,',len(all_names(rows)),'checked declarations and',len(controls),'rejections per prover.')
