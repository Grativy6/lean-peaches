"""Check proposed lines against the full set of matching rows. Reports include exact absences."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import build,call,audit,plan,layout,ask,message,same,comb
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def number(s):
    require(type(s) is str and re.fullmatch('0|[1-9][0-9]{0,5}',s),'Use unsigned decimal digits without leading zeroes')
    return int(s)

def parse(req):
    require(type(req) is str and req.isascii() and len(req)<=8192 and
            not re.search(r'[^ -~]',req),'Short ASCII requests only')
    z=req.split()
    require(3<=len(z)<=323 and z[0]=='audit','Expected audit m lines_csv and up to 320 match masks')
    m=number(z[1])
    require(m<=17,'Up to 17 rival names')
    d=[] if z[2]=='-' else list(map(number,z[2].split(',')))
    rows=list(map(number,z[3:]))
    require(len(d)<=63 and all(x<1<<m for x in d+rows),'Masks must use the listed rival names')
    return m,d,rows

def programs(d):return [build(d,i) for i in (0,3)]

def profile(m,d):
    if m<=7:return plan(m,d)
    a=layout(m,d)
    if isinstance(a,str):return a
    u,c,g=a
    # Independent upward scan. Every strict superset of an already covered
    # mask is redundant. Inspect all masks using one-deletion neighbors.
    meet=[all(r&s for r in d) for s in range(1<<m)]
    wanted=[s for s,ok in enumerate(meet) if ok and
            not any(meet[s^(1<<i)] for i in range(m) if s>>i&1)]
    return dict(area=u,shared=c,gaps=g,floor=comb(len(d),2),needed=wanted)

def trial(progs,req):
    m,d,rows=parse(req)
    req=' '.join(req.split())
    shape=profile(m,d)
    if isinstance(shape,str):
        for exe in progs:require(call(exe,[req])==[shape],'Different structural objection')
        raise ValueError('No paired cell report for this outline: '+shape)
    bill=audit(m,d,rows,shape)
    if m<=6:same(m,d,rows,bill)
    for exe in progs:require(call(exe,[ask(m,d),req])==[message(shape),message(bill)],'Different reader')
    return dict(request=req,response=message(bill),**bill)

def samples():
    return [
        'audit 6 15,23,25 33 10 44 18 52 24 42 63',
        'audit 6 15,23,25 33 10 44 18 18 24 42 63',
        'audit 6 15,23,25 33 10 44 18 52 24 42 63 2',
        'audit 6 15,23,25 33 10 44 18 2 24 42 63',
        'audit 2 1,2 3','audit 2 1,2','audit 2 2,1 0',
        'audit 3 3,5,6 3 5 6 7','audit 3 3,5,6 3 5 6 1',
        'audit 4 3,13 1 6 10','audit 4 3,13 6 10 7 11',
        'audit 4 7,11,13,14 3 5 6 9 10 12']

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
    def numeric(name,matrix):
        cells=array(array(row) for row in matrix)
        out.append(f'def {name} (i x : Nat) : Nat := ({cells}[i]?.getD [])[x]?.getD 0' if lean else
                   f'Definition {name} (i x : nat) : nat := nth x (nth i {cells} []) 0.')
    for j,item in enumerate(rows):
        m,d,records=parse(item['request']);k=len(d);n=len(records)
        out.append('')
        grid('lines'+str(j),[mask(u,m) for u in d])
        grid('rows'+str(j),[mask(u,m) for u in records])
        ids=dict(zip(item['needed'],item['index'],strict=True))
        targets=[[(1<<x)|(1<<y) for y in range(m)] for x in range(m)]
        grid('required'+str(j),[[s in ids for s in line] for line in targets])
        numeric('found'+str(j),[[ids.get(s,0) for s in line] for line in targets])
        table('conflicts'+str(j),[i+1 in item['conflict'] for i in range(n)],True)
        base=f'{k} {m} lines{j}'
        a=f'{base} {n} rows{j}'
        terms=f'{a} required{j} found{j}'
        proof(f'frame_{j}',f'FullBatch {base}',f'frame {base}'+refl*2)
        proof(f'cells_{j}',f'Cells {terms}',f'cells {terms}'+refl)
        flag=' '.join(str(b).lower() for b in [not item['missing'],not item['conflict'],item['status']=='fits'])
        explicit='' if lean else terms+' '
        body=f"conflicts{j} {item['floor']} {flag}"
        proof(f'report_{j}',f'Report {a} {body}',f'report {explicit}frame_{j} cells_{j} {body}'+refl*5)
    return '\n'.join(out)+'\n'

def all_names(rows):
    result=['frame','cells','covered','report']
    for j in range(len(rows)):
        result.extend([f'frame_{j}',f'cells_{j}',f'report_{j}'])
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
        rows=[trial(progs,s) for s in samples()]
        for item in rows:print(item['request'],'=>',item['response'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,key,value):
            b=copy.deepcopy(rows[i])
            b[key]=value
            return b
        wrong=copy.deepcopy(rows[0]);wrong['index'][0]=2
        phantom=copy.deepcopy(rows[1]);phantom['index'][4]=5
        missing=copy.deepcopy(rows[0]);missing['index'][3]=0
        silent=copy.deepcopy(rows[0]);silent['index'].pop();silent['needed'].pop()
        controls=[
            ('erase one obligation',silent,'cells'),
            ('insert unrelated label',tweak(0,'request','audit 6 15,23,17 33 10 44 18 52 24 42 63'),'frame'),
            ('point at wrong record',wrong,'cells'),
            ('reuse a duplicate for missing pair',phantom,'cells'),
            ('claim present row is missing',missing,'cells'),
            ('misstate lower bound',tweak(0,'floor',2),'report'),
            ('suppress missing indicator',tweak(1,'missing',[]),'report'),
            ('ignore conflicting row',tweak(2,'conflict',[]),'report'),
            ('move conflict to another row',tweak(2,'conflict',[8]),'report'),
            ('approve empty evidence',tweak(5,'status','fits'),'report'),
            ('deny a compatible example',tweak(0,'status','missing'),'report')]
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
