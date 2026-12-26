"""Certify the complete order count from a final selection, without an omission log."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import permutations
import shutil,re
from check import build,call,query,active,schedules,expected,ids,names
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def parse(request):
    fields=request.split()
    def number(x):
        require(re.fullmatch(r'0|[1-9][0-9]?',x),'Only decimal positions')
        return int(x)
    require(4<=len(fields)<=9 and fields[0]=='count','Expected count t cap retained quotes (up to 5 quotes)')
    t,k=map(number,fields[1:3])
    require(t<=5 and k<=17,'Proof receipts use up to five lines and cap up to 17')
    words=fields[4:]
    require(all((t==0 and w=='-') or (t>0 and len(w)==t and set(w)<=set('01')) for w in words),'quote word')
    kept=tuple([] if fields[3]=='-' else [number(i)-1 for i in fields[3].split(',')])
    require(len(set(kept))==len(kept) and all(0<=i<len(words) for i in kept),'supply distinct valid retained IDs')
    return t,k,words,kept

def programs(d):return [build(d,o,'summary') for o in (0,3)]

def trials(progs,inputs,pick=None):
    args=[parse(line) for line in inputs]
    a,b=(call(tool,inputs) for tool in progs)
    require(a==b,'builds')
    out=[]
    for line,data,reply in zip(inputs,args,a,strict=True):
        t,k,words,kept=data
        mask=sum(1<<i for i in kept)
        tests=active(t,k,words)
        orders=schedules(tests,len(words)).get(mask,[])
        result=expected(tests,len(words),mask,orders)
        require(result==reply,'full histories')
        if orders:
            lookups=[query(t,k,words,kept,'locate',names(w)) for w in orders]
            queries=[query(t,k,words,kept,'pick',z) for z in range(len(orders))]
            for tool in progs:
                require(call(tool,queries)==[names(w) for w in orders],'labels')
                require(call(tool,lookups)==list(map(str,range(len(orders)))),'ranks')
        if pick is not None:require(type(pick)==int and 0<=pick<len(orders),'pick an available label')
        chosen=pick if pick is not None else len(orders)//2
        first=[sum(bool(w) and w[0]==i for w in orders) for i in range(len(words))]
        out.append((line,result,len(orders),first,[(chosen,orders[chosen])] if orders else []))
    return out

def samples():
    return ['count 4 1 1,2,3 0111 1011 1100 0011 0110','count 4 1 3,4 0111 1011 1100 0011 0110',
            'count 4 1 2,3,5 0111 1011 1100 0011 0110','count 4 2 1,2,3 0111 1011 1100 0011 0110',
            'count 0 0 - -','count 0 0 -','count 0 0 1,2 - -','count 0 4 2 - - -',
            'count 3 1 2,3 010 011 100','count 2 0 1 00 11','count 2 2 1,2 01 10']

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
    for j,(req,result,total,first,variants) in enumerate(rows):
        t,k,words,kept=parse(req)
        m=len(words)
        matrix=array(flags(c=='1' for c in w if c!='-') for w in words)
        out.append('')
        out.append(f'def raw{j} (i x : Nat) : Bool := ({matrix}[i]?.getD [])[x]?.getD false' if lean else
                   f'Definition raw{j} (i x : nat) : bool := nth x (nth i {matrix} []) false.')
        table('keep'+str(j),[i in kept for i in range(m)],True)
        guard='false' if result.startswith('lost ') else 'true'
        base=f'{t} {k} {m} raw{j} keep{j}'
        form=f'{base} {guard} {total}'
        proof(f'outcome_{j}',f'Report {form}',f'report {form}'+refl*2)
        if guard=='true' and m:
            table('first'+str(j),first)
            stmt=f'Covers {base}'+(' ∧ ' if lean else ' /\\ ')+f'Agree {m} first{j} (firstCounts {base})'
            proof(f'branches_{j}',stmt,f'starts {base} first{j}'+refl*2)
        for z,w in variants:
            q=f'order{j}_{z}'
            table(q,w)
            proof(f'path_{j}_{z}',f'Specific {base} {q} {z}',f'specific {base} {q} {z}'+refl*3)
    return '\n'.join(out)+'\n'

def all_names(rows):
    return ['report','specific','starts']+[name for j,(q,msg,_,_,p) in enumerate(rows)
        for name in [f'outcome_{j}']+([f'branches_{j}'] if not msg.startswith('lost ') and parse(q)[2] else [])
         +[f'path_{j}_{z}' for z,w in p]]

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
        for req,result,c,f,v in rows:print(req,'=>',result,'label',v)
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        req,msg,c,f,v=rows[0]
        z,w=v[0]
        lost=rows[4]
        controls=[
            ('wrong total',(req,msg,c+1,f,v),'report'),
            ('first two nonzero branch counts traded',(req,msg,c,[0,0,12,5,8],v),'starts'),
            ('wrong order label',(req,msg,c,f,[(z+1,w)]),'specific'),
            ('repeated quote',(req,msg,c,f,[(z,(3,)*5)]),'specific'),
            ('uncovered count before check',(lost[0],lost[1],1,lost[3],[]),'report'),
            ('false coverage flag',(lost[0],'extra 1',0,lost[3],[]),'report')]
        for reason,entry,failed in controls:
            for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                             (False,['rocq','c','-q','Wrong.v'])]:
                p=d/cmd[-1]
                body=render([entry],lean)
                p.write_text(body,encoding='utf8',newline='\n')
                msg=run(d,*cmd,error=True)
                loc=re.search(r'Wrong\.lean:(\d+):' if lean else r'Wrong\.v", line (\d+),',msg)
                lines=[i for i,s in enumerate(body.splitlines(),1) if
                       ('exact '+failed+' ' if lean else 'exact ('+failed+' ') in s]
                require(loc and int(loc[1]) in lines and
                        ('mismatch' in msg.lower() if lean else 'expected to have type' in msg.lower()),msg[:750])
                print('REJECT',reason,p.name,digest(p))
        print('PASS',len(rows),'counts,',sum(len(t[-1]) for t in rows),'schedules,',len(all_names(rows)),'declarations and',len(controls),'controls per prover.')
