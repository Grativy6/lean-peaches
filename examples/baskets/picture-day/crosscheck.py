"""Rebuild concrete claims from two anonymous count rows. Replay in both languages."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import build,query,compare,cells,display,numbers,csv
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def parse(req):
    require(type(req) is str and req.isascii() and len(req)<=2048 and
            not re.search(r'[^ -~]',req),'Short ASCII requests only')
    fields=req.split()
    require(len(fields)==3 and fields[0]=='audit','Expected audit old_bins new_bins')
    a,b=map(numbers,fields[1:])
    require(1<=len(a)<=9 and len(b)==len(a)+1,'Use 1–9 old bins and one more new bin')
    require(max(sum(a),sum(b))<=256,'For proof receipts use up to 256 units per row')
    return a,b

def programs(d):return [build(d,i) for i in (0,3)]

def trial(progs,req):
    a,b=parse(req)
    r=cells(a,b)
    response=display(r)
    line=query(a,b)
    compare(progs,[(line,response)])
    return dict(request=line,response=response,**r)

def samples():
    return ['audit 76,72,44 55,63,45,29','audit 76,72,44 76,36,36,44',
            'audit 0,1,0 0,0,1,0','audit 0,1,0 0,1,0,0',
            'audit 76,72,44 77,35,36,44','audit 76,72,44 55,20,88,29',
            'audit 76,72,44 55,63,45,28','audit 0 0,0','audit 13 5,8',
            'audit 0,0,3 0,0,0,3','audit 4,0,0 4,0,0,0',
            'audit 2,1,3,2 1,2,1,3,1','audit 0,4 1,1,2','audit 9,1 4,3,3',
            'audit 0,0,0,0,0,0,0,0,256 0,0,0,0,0,0,0,0,0,256']

def render(rows,lean):
    out=[(ROOT/'proof'/('Reader.lean' if lean else 'Reader.v')).read_text().rstrip()]
    def table(n,v):
        data='['+(', ' if lean else ';').join(map(str,v))+']'
        out.append(f'def {n} (i : Nat) : Nat := {data}[i]?.getD 0' if lean else
                   f'Definition {n} (i : nat) := nth i {data} 0.')
    def proof(name,stmt,command):
        if lean:out.append(f'theorem {name} : {stmt} := by\n  exact {command}')
        else:out.append(f'Theorem {name} : {stmt}.\nProof. exact ({command}). Qed.')
    refl=' rfl' if lean else ' eq_refl'
    join=' ∧ ' if lean else ' /\\ '
    iff=' ↔ ' if lean else ' <-> '
    le='≤' if lean else '<='
    no='¬ ' if lean else '~ '
    for j,r in enumerate(rows):
        a,b=parse(r['request'])
        n=len(a)-1
        old,new,s,y,d=[f'{name}{j}' for name in ['oldRow','newRow','quiet','said','drops']]
        table(old,a);table(new,b)
        args=f'{n} {old} {new}'
        k=r['kind']
        if k=='fits':
            table(s,r['silent']);table(y,r['voice']);table(d,r['drop'])
            flag=str(r['same']).lower()
            proof(f'panel_{j}',f'Panel {args} {s} {y}',f'panelCheck {args} {s} {y}'+refl*4)
            line=(f'∀ u v,Panel {args} u v → ∀ i,i≤{n} → u i={s} i ∧ v i={y} i' if lean else
                  f'forall u v, Panel {args} u v -> forall i,i<={n} -> u i={s} i /\\ v i={y} i')
            proof(f'forced_{j}',line,f'forcedCheck {args} {s} {y} panel_{j}')
            condition=f'Omit {args}{iff}{flag}=true'
            first=f'({"∀" if lean else "forall"} i,i{le}{n} {"→" if lean else "->"} {d} i=RandomDrop {n} {new} i)'
            proof(f'random_{j}',first+join+f'({condition})',f'randomCheck {args} {d} {flag}'+refl*2)
            if n==2:
                l,u=r['span']
                line=f'{"∀" if lean else "forall"} k, Realizes {old} {new} k{iff}{l}{le}k{join}k{le}{u}'
                proof(f'span_{j}',line,f'spanCheck {old} {new} {s} {y} {l} {u} panel_{j}'+refl*2)
        else:
            if k=='total':
                l,u=r['left'],r['right']
                detail=f'accMass {old} {n+1}={l}{join}accMass {new} {n+2}={u}'
            else:
                l,u=r['i'],r['gap']
                x=f'accMass {old} {l if k=="below" else l+1}'
                y=f'accMass {new} {l+1}'
                if k=='above':x,y=y,x
                detail=f'{x}={y}+{u}{join}0<{u}'
            proof(f'failed_{j}',no+'Possible '+args+join+detail,f'{k}Check {args} {l} {u}'+refl*3)
    return '\n'.join(out)+'\n'

def all_names(rows):
    out=['allTests_iff','panelCheck','forcedCheck','randomCheck','spanCheck','totalCheck','belowCheck','aboveCheck']
    for i,r in enumerate(rows):
        if r['kind']!='fits':out.append(f'failed_{i}')
        else:
            out.extend(f'{name}_{i}' for name in ['panel','forced','random'])
            if 'span' in r:out.append(f'span_{i}')
    return out

def sources(rows):
    return {'Tables.lean':render(rows,True).encode(),'Tables.v':render(rows,False).encode()}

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
    for name in ('Tables.lean','Tables.v'):(d/name).write_bytes(files[name])
    run(d,'lean','-j2','-DwarningAsError=true','-o','Tables.olean','Tables.lean')
    names=all_names(rows)+list(extras)
    (d/'Detail.lean').write_text('import Tables\n'+''.join('#print axioms '+k+'\n' for k in names))
    report=run(d,'lean','-j2','-DwarningAsError=true','Detail.lean').strip()
    lines=report.splitlines()
    require(len(lines)==len(names),'Lean claim count')
    for name,v in zip(names,lines):
        a=re.fullmatch("'"+name+r"' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",v)
        require(a and (not a[1] or set(a[1].split(', '))<={'propext','Quot.sound','Classical.choice'}),v)
    print(report)
    nd=d/'Receipt.ndjson'
    with nd.open('wb') as f:run(d,'leanexport','Tables','--',*names,stream=f)
    h=digest(nd)
    require('Lean default kernel accepts' in run(d,'leanchecker','--from-export',str(nd)),'Lean replay')
    out=run(d,'lean4lean','-v','--import',str(nd))
    added={l.split('adding thmDecl ',1)[1].split()[0] for l in out.splitlines() if 'adding thmDecl ' in l}
    require(set(names)<=added and h==digest(nd),'lean4lean receipt')
    print('PASS Lean receipt in both readers',h,flush=True)
    run(d,'rocq','c','-q','Tables.v')
    (d/'Detail.v').write_text('Require Tables.\n'+''.join('Print Assumptions Tables.'+k+'.\n' for k in names))
    proof=run(d,'rocq','c','-q','Detail.v')
    require(proof.count('Closed under the global context')==len(names) and 'Axioms:' not in proof,proof)
    run(d,'rocqchk','-silent','Tables')
    print('PASS Rocq receipt and dependency check',digest(d/'Tables.v'),flush=True)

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
        def tweak(i,**change):
            b=copy.deepcopy(rows[i])
            b.update(change)
            return b
        controls=[
            ('move one silent count',tweak(0,silent=[54,43,15]),'panelCheck'),
            ('move one speaking count',tweak(0,voice=[22,29,29]),'panelCheck'),
            ('claim equality after copying',tweak(1,same=True),'randomCheck'),
            ('alter random weights',tweak(0,drop=[227,217,132]),'randomCheck'),
            ('exclude the actual minimum',tweak(0,span=[37,108]),'spanCheck'),
            ('hide a possible disagreement',tweak(0,span=[36,107]),'spanCheck'),
            ('change an excess',tweak(4,gap=2),'aboveCheck'),
            ('claim a different shortage',tweak(5,gap=0),'belowCheck'),
            ('report mass as matched',tweak(6,right=192),'totalCheck')]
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
