"""Bind a schedule, a proposed ending and a checked explanation to each outcome."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import build,call,literal,code,deck,audit,question
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def parse(request):
    fields=request.split()
    def number(x):
        require(re.fullmatch(r'0|[1-9][0-9]?',x),'Only decimal positions')
        return int(x)
    require(5<=len(fields)<=15 and fields[0]=='audit','Expected audit t cap order tickets quotes (up to 10 quotes)')
    t,k=map(number,fields[1:3])
    require(t<=5 and k<=17,'Proof receipts use up to five lines and cap up to 17')
    words=fields[5:]
    require(all((t==0 and w=='-') or (t>0 and len(w)==t and set(w)<=set('01')) for w in words),'quote word')
    order=[] if fields[3]=='-' else [number(i)-1 for i in fields[3].split(',')]
    require(sorted(order)==list(range(len(words))),'supply each index once')
    tokens=[] if fields[4]=='-' else [x if x=='*' else number(x) for x in fields[4].split(',')]
    require(len(tokens)==len(words) and all(x=='*' or x<=len(deck(t,k)) for x in tokens),'one legal ticket per quote')
    return t,k,words,order,tokens

def programs(d):return [build(d,o) for o in (0,3)]

def trials(progs,inputs):
    items=[parse(q) for q in inputs]
    issues=[question(t,k,w,o) for t,k,w,o,_ in items]
    original,second=(call(tool,inputs+issues) for tool in progs)
    require(original==second,'Rust builds')
    out=[]
    for req,args,actual,issued in zip(inputs,items,original[:len(items)],original[len(items):],strict=True):
        t,k,words,order,tokens=args
        data=literal(t,k,words,order)
        require(issued==code(data[-1]) and actual==audit(data,tokens,order),'direct acceptance sets')
        cards=list(map(int,actual.split()[1].split(','))) if actual.startswith('ok ') and words else data[-1]
        out.append((req,actual,cards))
    return out

def samples():
    return ['audit 3 2 1,2,3 1,1,0 100 010 101','audit 3 2 3,1,2 1,1,0 100 010 101',
            'audit 3 1 1,2,3 2,0,1 100 001 011','audit 2 1 1,2 1,0 00 01',
            'audit 4 1 4,1,2,3 1,3,4,0 0011 0101 0110 1001',
            'audit 4 1 1,2,3,4 *,*,*,0 0011 0101 0110 1001',
            'audit 4 1 4,1,2,3 *,*,*,0 0011 0101 0110 1001',
            'audit 4 2 4,1,2,3 *,*,*,0 0011 0101 0110 1001',
            'audit 2 1 1,2 *,* 00 01','audit 0 0 - -','audit 0 2 1,2 0,1 - -',
            'audit 2 0 2,1 *,0 11 00','audit 2 5 1,2 1,1 10 01',
            'audit 5 2 1,2,3,4,5 0,0,*,*,* 10000 01000 00100 00010 00001']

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
    for n,(req,result,cards) in enumerate(rows):
        t,k,words,order,submitted=parse(req)
        m=len(words)
        matrix=array(flags(c=='1' for c in w if c!='-') for w in words)
        out.append('')
        out.append(f'def raw{n} (i x : Nat) : Bool := ({matrix}[i]?.getD [])[x]?.getD false' if lean else
                   f'Definition raw{n} (i x : nat) : bool := nth x (nth i {matrix} []) false.')
        table('rank'+str(n),[order.index(i) for i in range(m)])
        table('ending'+str(n),cards,True)
        table('reasons'+str(n),[max(b-1,0) for b in cards])
        base=f'{t} {k} {m} raw{n}'
        actual=f'{base} rank{n} ending{n} reasons{n}'
        proof(f'report_{n}','Decision '+actual, 'certify '+actual+(' rfl rfl rfl' if lean else ' eq_refl eq_refl eq_refl'))
        kind,*parts=result.split()
        if kind=='ok':continue
        neg='¬' if lean else '~'
        if kind in ('lost','extra','early'):
            i=next(i for i in range(m) if bool(cards[i])!=bool(submitted[i]))
            table('wanted'+str(n),submitted,True)
            stmt=f'{neg}Ends {base} rank{n} wanted{n}'
            step=(f'wrong_list report_{n} wanted{n} {i} (by decide) (by decide)' if lean else
                  f'wrong_list {actual} report_{n} wanted{n} {i} ltac:(lia) ltac:(discriminate)')
        else:
            i,j=[int(p)-1 for p in parts[:2]]
            b=submitted[i]-1
            mark=f'(Trim {t} {k} raw{n} {i} {b})'
            solo=f'Alone {base} ending{n} {i} {mark}'
            if kind=='late':
                prior=f'Timely {base} rank{n} ending{n} {i} {mark}'
                stmt=solo+(' ∧ ' if lean else ' /\\ ')+neg+prior
                step=(f'too_late (j:={j}) (by decide) rfl (by decide) (by decide) rfl (by decide)' if lean else
                      f'too_late {base} rank{n} ending{n} {i} {j} {b} ltac:(apply Nat.ltb_lt;reflexivity) eq_refl ltac:(lia) ltac:(lia) eq_refl ltac:(apply Nat.leb_le;reflexivity)')
            else:
                require(kind=='shared','unknown classification')
                stmt=neg+solo
                step=(f'still_there (j:={j}) (by decide) (by decide) rfl rfl' if lean else
                      f'still_there {base} ending{n} {i} {j} {mark} ltac:(lia) ltac:(lia) eq_refl eq_refl')
        proof(f'objection_{n}',stmt,step)
    return '\n'.join(out)+'\n'

def all_names(rows):
    return ['certify','too_late','still_there','wrong_list']+[
            tag+str(i) for i,(_,v,_) in enumerate(rows) for tag in
            (['report_'] if v.startswith('ok ') else ['report_','objection_'])]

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
        for j,(q,a,actual) in enumerate(rows):print('report',j,q,'=>',a,'verified',code(actual))
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        bad=[
            ('late plate accepted',samples()[3],[1,0]),
            ('one item too early',samples()[0],[1,1,0]),
            ('final-only list on wrong order',samples()[5],[2,3,4,0]),
            ('over the review cap',samples()[7],[2,3,4,0]),
            ('competing survivor',samples()[4],[1,3,4,0]),
            ('unsupported empty copy','audit 0 0 1 0 -',[0])]
        for reason,req,offered in bad:
            for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                             (False,['rocq','c','-q','Wrong.v'])]:
                p=d/cmd[-1]
                p.write_text(render([(req,'ok forged',offered)],lean),encoding='utf8',newline='\n')
                msg=run(d,*cmd,error=True)
                loc=re.search(r'Wrong\.lean:(\d+):' if lean else r'Wrong\.v", line (\d+),',msg)
                require(loc and int(loc[1])==len(p.read_text().splitlines()) and
                        ('mismatch' in msg.lower() if lean else 'expected to have type' in msg.lower()),msg[:800])
                print('REJECT',reason,p.name,digest(p))
        print('PASS',len(rows),'schedules,',len(all_names(rows)),'audited declarations per language including helper theorems,',len(bad),'rejections each.')
