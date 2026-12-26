"""Replay a deletion proposal with two Rust builds, literal Python tests and proof receipts."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import active,build,call,encode,greedy,keep
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def parse(request):
    fields=request.split()
    def number(x):
        require(re.fullmatch(r'0|[1-9][0-9]?',x),'Only decimal positions')
        return int(x)
    require(4<=len(fields)<=14 and fields[0]=='run','Expected run t cap order quotes (up to 10 quotes)')
    t,k=map(number,fields[1:3])
    require(t<=5 and k<=17,'Proof receipts use up to five lines and cap up to 17')
    words=fields[4:]
    require(all((t==0 and w=='-') or (t>0 and len(w)==t and set(w)<=set('01')) for w in words),'quote word')
    order=[] if fields[3]=='-' else [number(i)-1 for i in fields[3].split(',')]
    require(sorted(order)==list(range(len(words))),'supply each index once')
    return t,k,words,order

def trials(progs,inputs):
    items=[parse(q) for q in inputs]
    left,right=(call(tool,inputs) for tool in progs)
    require(left==right,'Rust builds')
    out=[]
    for request,answer,args in zip(inputs,left,items,strict=True):
        t,k,words,order=args
        tests=active(t,k,words)
        live=greedy(tests,order)
        require(answer==keep(tests,live),'direct acceptance sets')
        out.append((request,answer))
    return out

def samples():
    four=['0011','0101','0110','1001']
    seven=['0000','0011','0101','0110','1001','1010','1100']
    return [encode(4,1,four,x) for x in [(3,0,1,2),(0,1,2,3)]]+[
        encode(4,2,seven,x) for x in [list(range(7)),list(reversed(range(7)))]]+[
        'run 4 2 1,2,3,4 0011 0101 0110 1001','run 3 1 1,2,3 011 101 110',
        'run 0 0 -','run 0 7 1,2 - -','run 2 0 3,1,2 01 10 11',
        'run 2 3 1,2,3 01 10 11','run 5 2 1,2,3,4,5 10000 01000 00100 00010 00001']

def render(rows,lean):
    out=[(ROOT/'proof'/('Reader.lean' if lean else 'Reader.v')).read_text().rstrip()]
    def array(xs):return '['+(', ' if lean else ';').join(map(str,xs))+']'
    def grid(name,words):
        data=array(array('true' if x=='1' else 'false' for x in w if x!='-') for w in words)
        out.append(f'def {name} (i x : Nat) : Bool := ({data}[i]?.getD [])[x]?.getD false' if lean else
                   f'Definition {name} (i x : nat) : bool := nth x (nth i {data} []) false.')
    for j,(req,result) in enumerate(rows):
        t,k,words,_=parse(req)
        chosen=[tuple(map(int,v.split(':'))) for v in result.split()[1:]]
        r=len(chosen)
        selection=array(i-1 for i,w in chosen)
        out.append('')
        grid('source'+str(j),words)
        out.append(f'def retained{j} (i : Nat) : Nat := {selection}[i]?.getD 0' if lean else
                   f'Definition retained{j} (i : nat) : nat := nth i {selection} 0.')
        grid('marks'+str(j),[''.join(str(w>>a&1) for a in range(t)) for _,w in chosen])
        form=f'{t} {k} {len(words)} source{j} {r} retained{j} marks{j}'
        if lean:
            out.append(f'theorem report_{j} : Report {form} := by')
            out.append(f'  exact certify {form} rfl rfl')
        else:
            out.append(f'Theorem report_{j} : Report {form}.')
            out.append(f'Proof. exact (certify {form} eq_refl eq_refl). Qed.')
    return '\n'.join(out)+'\n'

def sources(rows):
    return {'Invoice.lean':render(rows,True).encode(),'Invoice.v':render(rows,False).encode()}

def all_names(rows):
    return ['certify']+['report_'+str(i) for i in range(len(rows))]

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
        rows=trials([build(d,k) for k in (0,3)],samples())
        for j,(q,a) in enumerate(rows):print('report',j,q,'=>',a)
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        q,a=rows[0]
        cases=[
            ('cap raised',q.replace('4 1 ','4 2 '),a),
            ('missing quote',q,'keep 1:2 2:4'),
            ('nonprivate test',q,'keep 1:1 2:4 3:8'),
            ('test too large',q,'keep 1:3 2:4 3:8'),
            ('slot out of range',q,'keep 5:2 2:4 3:8'),
            ('duplicated slot',q,'keep 1:2 2:4 3:8 1:2')]
        for reason,req,reply in cases:
            for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                             (False,['rocq','c','-q','Wrong.v'])]:
                p=d/cmd[-1]
                p.write_text(render([(req,reply)],lean),encoding='utf8',newline='\n')
                msg=run(d,*cmd,error=True)
                loc=re.search(r'Wrong\.lean:(\d+):' if lean else r'Wrong\.v", line (\d+),',msg)
                require(loc and int(loc[1])==len(p.read_text().splitlines()) and
                        ('mismatch' in msg.lower() if lean else 'expected to have type' in msg.lower()),msg[:800])
                print('REJECT',reason,p.name,digest(p))
        print('PASS',len(rows),'certified lists per prover and',len(cases),'rejections each.')
        # This is intentionally a positive control. The proof concerns the
        # selected list. A different order may preserve every answer too.
        altered=sources([(rows[1][0],a)])
        require(altered==sources([(q,a)]) and a!=rows[1][1],'list versus history')
        print('PASS distinct request, unchanged proposition, different greedy result.')
