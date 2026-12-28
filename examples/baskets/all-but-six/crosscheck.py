"""Check a complete table of possible diagnostics for one fixed list."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import build,call,decode,ask,direct,names,previous,target,modes
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def number(s):
    require(type(s) is str and re.fullmatch('0|[1-9][0-9]{0,5}',s),'Use unsigned decimal digits without leading zeroes')
    return int(s)

def parse(req):
    require(type(req) is str and req.isascii() and len(req)<=128 and
            not re.search(r'[^ -~]',req),'Short ASCII requests only')
    z=req.split()
    require(len(z)==4 and z[0]=='cover' and z[2] in modes,'Expected cover k advertised|usable labels')
    k=number(z[1])
    w=[] if z[3]=='-' else list(map(number,z[3].split(',')))
    require(k<=7 and len(w)<=6,'The paired table reader takes up to seven types and six records')
    require(all(i<=k+1 for i in w),'Use 0 for conflicts and k+1 for compatible extras')
    return k,z[2],w

def programs(d):return [build(d,i) for i in (0,3)],build(d,3,'slots')

def trial(progs,req):
    k,mode,w=parse(req)
    req=' '.join(req.split())
    tools,prior=progs
    first=call(tools[0],[req])[0]
    for exe in tools[1:]:require(call(exe,[req])==[first],'Builds differ')
    results=decode(k,mode,w,first)
    desired,work=direct(k,w)
    require(set(results)==desired[modes.index(mode)],'Unreachable or missing setting')
    back=previous(k,w,results)
    for (_,z),reply in zip(back,call(prior,[line for line,_ in back]),strict=True):
        require(reply.startswith(f'score {z} '),'Wrong slot verdict')
    rows=[dict(code=z,**r) for z,r in results.items()]
    return dict(request=req,response=first,cases=rows,
                absent=sorted(set(range(16))-set(results)),full=set(results)==target)

def samples():
    return ['cover 3 advertised 0,0,4,4','cover 3 usable 0,0,4,4',
            'cover 4 usable 0,0,1,5,5','cover 4 usable 0,0,1,1,5',
            'cover 4 usable 1,1,2,0','cover 0 usable -','cover 2 advertised 1,2',
            'cover 1 advertised 0','cover 3 advertised 0,0,4','cover 5 usable 6,1,1,0,0,6']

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
    refl=' rfl' if lean else ' eq_refl'
    for j,item in enumerate(rows):
        k,mode,w=parse(item['request']);n=len(w)
        out.append('')
        table('raw'+str(j),w)
        by={r['code']:r for r in item['cases']}
        require(len(by)==len(item['cases']) and all(0<=z<16 for z in by),'duplicate or invalid code')
        require(all(len(v['locks'])==n for v in by.values()),'lock length')
        table('hit'+str(j),[i in by for i in range(16)],True)
        grid('pins'+str(j),[by.get(i,{}).get('locks',[]) for i in range(16)])
        table('check'+str(j),[by.get(i,{}).get('rechecks',0) for i in range(16)])
        table('plus'+str(j),[by.get(i,{}).get('additions',0) for i in range(16)])
        base=f'{k} {n} raw{j} '+str(mode=='usable').lower()
        args=f'{base} hit{j}'
        case=f'{args} pins{j} check{j} plus{j}'
        proof(f'positive_{j}',f'TestCases {case}',f'attest {case}'+refl)
        explicit='' if lean else case+' '
        proof(f'closure_{j}',f'SoundList {args}',f'exactList {explicit}positive_{j}'+refl)
        q=str(item['full']).lower()
        explicit='' if lean else args+' '
        iff=' ↔ ' if lean else ' <-> '
        proof(f'full_{j}',f'EveryCode {base}{iff}{q}=true',f'verdict {explicit}closure_{j} {q}'+refl)
    return '\n'.join(out)+'\n'

def all_names(rows):
    result=['attest','exactList','verdict']
    for j in range(len(rows)):
        result.extend([f'positive_{j}',f'closure_{j}',f'full_{j}'])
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
        def tweak(i,z,**change):
            b=copy.deepcopy(rows[i])
            next(x for x in b['cases'] if x['code']==z).update(change)
            return b
        lost=copy.deepcopy(rows[0]);lost['cases']=[e for e in lost['cases'] if e['code']!=14]
        lie=copy.deepcopy(rows[1]);lie['full']=True
        six=copy.deepcopy(rows[0]);six['cases'].append(dict(code=6,rechecks=1,additions=0,locks=[0,0,1,1]))
        cap=copy.deepcopy(rows[0]);cap['request']=cap['request'].replace('advertised','usable')
        tape=copy.deepcopy(rows[2]);tape['request']='cover 4 usable 0,0,1,1,5'
        controls=[('drop a reachable code',lost,'exactList'),('insert six',six,'attest'),
           ('pretend full coverage',lie,'verdict'),('switch modes',cap,'attest'),
           ('duplicate a witness',tape,'attest'),('remove lock veto',tweak(0,7,locks=[0,0,1,1]),'attest'),
           ('one recheck short',tweak(0,0,rechecks=1),'attest'),
           ('too many additions',tweak(0,0,additions=4),'attest'),
           ('same warning, unusable allowance',tweak(2,2,rechecks=4),'attest')]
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
