"""Rebuild one or several overlap audits. Check the actual numerical claims separately."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import build,query,compare,select,summarize,display,numbers,csv
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def parse(req):
    require(type(req) is str and req.isascii() and len(req)<=2048 and
            not re.search(r'[^ -~]',req),'Short ASCII requests only')
    fields=req.split()
    require(len(fields)==4 and fields[0]=='audit' and re.fullmatch(r'0|[1-9][0-9]{0,2}',fields[1]),
            'Expected audit target old_bins new_bins')
    a,b=map(numbers,fields[2:])
    k=int(fields[1])
    require(1<=len(a)<=9 and len(b)==len(a)+2,'Use 1–9 old bins and two more new bins')
    require(max(sum(a),sum(b),k)<=256,'Use up to 256 per row and target')
    return a,b,k

def programs(d):return [build(d,i) for i in (0,3)]

def trial(progs,req):
    a,b,k=parse(req)
    r=select(a,b,summarize(a,b),k)
    response=display(r)
    line=query(a,b,k)
    compare(progs,[(line,response)])
    return dict(request=line,response=response,**r)

def samples():
    return ['audit 6 7,2,6,2,6 1,4,6,3,4,4,1','audit 2 2,1,2 0,2,1,2,0',
            'audit 3 7,2,6,2,6 1,4,6,3,4,4,1','audit 0 1,1 0,1,1,0',
            'audit 1 1,1 0,1,1,0','audit 0 3,0,2 0,0,2,1,2',
            'audit 1 3,1,2 4,0,0,0,2','audit 1 3,0,2 0,0,3,1,2',
            'audit 0 0 0,0,0','audit 4 9 2,3,4','audit 1 4,0,3 1,3,0,2,1',
            'audit 2 1,1,1,1,1 0,1,1,1,1,1,0','audit 256 0,0,0,0,0,0,0,0,256 0,0,0,0,0,0,0,0,0,0,256',
            'audit 0 1,2 0,0,0,3','audit 0 1,1 0,0,0,2']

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
        a,b,k=parse(r['request'])
        n=len(a)
        old,new,d,t,z,c,w,s,v,f=[f'{name}{j}' for name in
                  ['oldRow','newRow','forced','single','step','bill','ceiling','stay','alone','bothNew']]
        table(old,a);table(new,b)
        args=f'{n} {old} {new}'
        case=r['kind']
        all_='∀' if lean else 'forall'
        some='∃' if lean else 'exists'
        arr='→' if lean else '->'
        if case=='fits':
            l,u=r['low'],r['high']
            table(d,r['base']);table(t,r['room']);table(w,r['windows'])
            table(c,r['price']);table(z,[0,*r['peak']])
            proof(f'fit_{j}',f'Fits {args}',f'fitCheck {args}'+refl*3)
            stmt=f'({all_} k,Occurs {args} k{iff}{l}{le}k{join}k{le}{u}){join}(UniqueLedger {args}{iff}{l}={u})'
            proof(f'range_{j}',stmt,f'rangeCheck {args} {l} {u} fit_{j}'+refl*2)
            index='(i+1)' if lean else '(S i)'
            stmt=(f'({all_} i,i{le}{n} {arr} Room {args} i={t} i){join}'+
                  f'({all_} i,i<{n} {arr} Base {args} {index}={d} i{join}'+
                  f'{all_} k,({some} f,Flows {args} f{join}f {index}=k){iff}{d} i{le}k{join}k{le}{w} i)')
            proof(f'bins_{j}',stmt,f'binCheck {args} {d} {t} {w} fit_{j}'+refl*3)
            m=u-l
            stmt=join.join([f'Trade {n} {t} {z}',f'Price {n} {t} {c}',f'Amount {n} {z}={m}',
                            f'Amount {n} {c}={m}',f'Limit {n} {t}={m}'])
            proof(f'bill_{j}',stmt,f'billCheck {n} {t} {z} {c} {m}'+refl*6)
            if r['status']=='yes':
                table(s,r['stays']);table(v,r['singles']);table(f,[0,*r['doubles']])
                stmt=join.join([f'Ledger {args} {s} {v} {f}',f'Amount {n} {f}={k}',f'Occurs {args} {k}'])
                proof(f'claim_{j}',stmt,f'claimCheck {args} {s} {v} {f} {k}'+refl*6)
            else:
                first=f'range_{j}.1' if lean else f'(proj1 range_{j})'
                proof(f'claim_{j}',no+f'Occurs {args} {k}',f'outsideCheck {args} {l} {u} {k} {first}'+refl)
        else:
            if case=='total':
                l,u=r['left'],r['right']
                detail=f'Old {n} {old} {n+1}={l}{join}accMass {new} {n+2}={u}'
            else:
                l,u=r['i']-(case=='below'),r['gap']
                x=f'Old {n} {old} {l if case=="below" else l+1}'
                y=f'accMass {new} {r["i"]+1}'
                if case=='above':x,y=y,x
                detail=f'{x}={y}+{u}{join}0<{u}'
            proof(f'failed_{j}',no+f'({some} f,Flows {args} f)'+join+detail,
                  f'{case}Check {args} {l} {u}'+refl*3)
    return '\n'.join(out)+'\n'

def all_names(rows):
    out=['allTests_iff','fitCheck','rangeCheck','binCheck','billCheck','claimCheck',
         'outsideCheck','totalCheck','belowCheck','aboveCheck']
    for i,r in enumerate(rows):
        if r['kind']!='fits':out.append(f'failed_{i}')
        else:out.extend(f'{name}_{i}' for name in ['fit','range','bins','bill','claim'])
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
            ('move a double keeping the total',tweak(0,doubles=[3,1,1,0,1]),'claimCheck'),
            ('change the count at rest',tweak(0,stays=[1,3,1,0,1]),'claimCheck'),
            ('misquote the minimum',tweak(0,low=3),'rangeCheck'),
            ('propose a sum of unrelated maxima',tweak(1,high=2),'rangeCheck'),
            ('change a single capacity',tweak(0,room=[4,1,4,2,4]),'binCheck'),
            ('shift the forced minimum',tweak(0,base=[1,1,1,0,1]),'binCheck'),
            ('overstate a local maximum',tweak(1,windows=[2,1,0]),'binCheck'),
            ('spend a shared single twice',tweak(1,peak=[1,1,0]),'billCheck'),
            ('omit a required price',tweak(0,price=[0,2,0,0,0]),'billCheck'),
            ('refuse a feasible total',tweak(0,status='high'),'outsideCheck'),
            ('move a shortage',tweak(5,gap=2),'belowCheck'),
            ('move an excess',tweak(6,gap=2),'aboveCheck'),
            ('equalize grand totals',tweak(7,right=5),'totalCheck')]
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
