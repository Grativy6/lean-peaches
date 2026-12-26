"""Prove the number of schedules for a proposed fixed omission sequence."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import permutations
import shutil,re
from check import build,call,query,active,evaluate,indexed,greedy,names
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def parse(request):
    fields=request.split()
    def number(x):
        require(re.fullmatch(r'0|[1-9][0-9]?',x),'Only decimal positions')
        return int(x)
    require(4<=len(fields)<=10 and fields[0]=='count','Expected count t cap omitted-in-order quotes (up to 6 quotes)')
    t,k=map(number,fields[1:3])
    require(t<=5 and k<=17,'Proof receipts use up to five lines and cap up to 17')
    words=fields[4:]
    require(all((t==0 and w=='-') or (t>0 and len(w)==t and set(w)<=set('01')) for w in words),'quote word')
    drops=tuple([] if fields[3]=='-' else [number(i)-1 for i in fields[3].split(',')])
    require(len(set(drops))==len(drops) and all(0<=i<len(words) for i in drops),'supply distinct valid omission indices')
    return t,k,words,drops

def programs(d):return [build(d,o,'route') for o in (0,3)]

def trials(progs,inputs):
    items=[parse(q) for q in inputs]
    left,right=(call(tool,inputs) for tool in progs)
    require(left==right,'Rust builds')
    out=[]
    for req,args,actual in zip(inputs,items,left,strict=True):
        t,k,words,drops=args
        tests=active(t,k,words)
        expected,waits=evaluate(tests,len(words),drops)
        require(actual==expected,'direct price comparisons')
        matches=set()
        for w in permutations(range(len(words))):
            final=greedy(tests,w)
            if tuple(i for i in w if i not in final)==drops:matches.add(w)
        if expected.startswith('ok '):
            total=int(expected.split()[1])
            require(len(matches)==total,'number of orders')
            orders=[indexed(drops,waits,z) for z in range(total)]
            require(set(orders)==matches,'schedules')
            picks=[query(t,k,words,drops,'pick',z) for z in range(total)]
            lookups=[query(t,k,words,drops,'locate',names(w)) for w in orders]
            for tool in progs:
                require(call(tool,picks)==[names(w) for w in orders],'reconstruction')
                require(call(tool,lookups)==list(map(str,range(total))),'lookup')
            examples=[(z,orders[z]) for z in sorted({0,total//2,total-1})]
        else:
            require(not matches,'impossibility')
            examples=[]
        out.append((req,actual,waits,examples))
    return out

def samples():
    return ['count 4 1 4,5 0111 1011 1100 0011 0110','count 4 1 5,4 0111 1011 1100 0011 0110',
            'count 4 1 1,2,5 0111 1011 1100 0011 0110','count 4 2 4,5 0111 1011 1100 0011 0110',
            'count 4 1 - 0111 1011 1100 0011 0110','count 0 0 -','count 0 0 1 -',
            'count 0 1 2,1 - - -','count 2 1 - 01 10','count 2 5 1 10 00',
            'count 4 1 1,2 0011 0101 0110 1001','count 4 1 4 0011 0101 0110 1001',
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
    for j,(req,result,waits,examples) in enumerate(rows):
        t,k,words,drops=parse(req)
        m,b=len(words),len(drops)
        n=m-b
        matrix=array(flags(c=='1' for c in w if c!='-') for w in words)
        out.append('')
        out.append(f'def raw{j} (i x : Nat) : Bool := ({matrix}[i]?.getD [])[x]?.getD false' if lean else
                   f'Definition raw{j} (i x : nat) : bool := nth x (nth i {matrix} []) false.')
        kind,num,*_=result.split()
        order=list(drops)+([x for x,h,v in waits] if kind=='ok' else [i for i in range(m) if i not in drops])
        table('label'+str(j),order)
        form=f'{t} {k} {b} {n} raw{j} label{j}'
        if kind=='ok':
            table('limit'+str(j),[h for x,h,v in waits])
            form+=f' limit{j}'
            proof(f'report_{j}',f'Inventory {form} {num}',f'inventory {form} {num}'+
                  (' rfl rfl rfl rfl' if lean else ' eq_refl eq_refl eq_refl eq_refl'))
            for z,w in examples:
                q=f'rank{j}_{z}'
                table(q,[w.index(i) for i in range(m)])
                term=(f'sample report_{j} {z} {q} (by decide) rfl rfl' if lean else
                      f'sample {form} {num} report_{j} {z} {q} ltac:(lia) eq_refl eq_refl')
                proof(f'route_{j}_{z}',f'Sample {form} {z} {q}',term)
        elif kind=='extra':
            i=order.index(int(num)-1)
            proof(f'report_{j}',f'Impossible {form}',f'redundant {form} {i}'+
                  (' rfl (by decide) (by decide) rfl' if lean else ' eq_refl ltac:(lia) ltac:(lia) eq_refl'))
        else:
            mask=int(num)
            table('test'+str(j),[mask>>v&1 for v in range(t)],True)
            i=next(i for i,q in enumerate(order) if not any(bit=='1' and mask>>x&1 for x,bit in enumerate(words[q])))
            proof(f'report_{j}',f'Impossible {form}',f'missing {form} test{j} {i}'+
                  (' rfl (by decide) (by decide) rfl rfl' if lean else
                   ' eq_refl ltac:(lia) ltac:(apply Nat.leb_le;reflexivity) eq_refl eq_refl'))
    return '\n'.join(out)+'\n'

def all_names(rows):
    return ['inventory','sample','missing','redundant']+[
            label for i,(_,_,_,ex) in enumerate(rows) for label in
            [f'report_{i}']+[f'route_{i}_{z}' for z,w in ex]]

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
        for i,(req,res,wait,ex) in enumerate(rows):print('report',i,req,'=>',res,'labels',','.join(str(z) for z,w in ex))
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        q,result,waits,ex=rows[0]
        z,w=ex[0]
        controls=[
            ('changed count',(q,result.replace('15','16'),waits,[])),
            ('omissions reversed with stale waits',(rows[1][0],result,waits,[])),
            ('survivors out of threshold order',(q,'ok 20',[waits[1],waits[0],waits[2]],[])),
            ('repeated quote ID',(q,'ok 10',[waits[0],waits[0],waits[2]],[])),
            ('wrong label for legal route',(q,result,waits,[(1,w)])),
            ('label too high',(q,result,waits,[(15,w)]))]
        for reason,entry in controls:
            for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                             (False,['rocq','c','-q','Wrong.v'])]:
                p=d/cmd[-1]
                p.write_text(render([entry],lean),encoding='utf8',newline='\n')
                msg=run(d,*cmd,error=True)
                loc=re.search(r'Wrong\.lean:(\d+):' if lean else r'Wrong\.v", line (\d+),',msg)
                require(loc and int(loc[1])==len(p.read_text().splitlines()) and
                        (('mismatch' in msg.lower() or 'decide' in msg) if lean else
                         ('expected to have type' in msg.lower() or 'Cannot find witness' in msg)),msg[:750])
                print('REJECT',reason,p.name,digest(p))
        print('PASS',len(rows),'inventories,',sum(len(e) for _,_,_,e in rows),'concrete labels,',len(all_names(rows)),'audited declarations per language and',len(controls),'rejections each.')
