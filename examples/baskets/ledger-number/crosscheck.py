"""Generate concrete packet statements using exact integer rows and a separate visible request."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ
from check import (numbers,csv,previous,build,compare,summarize,count,spectrum,bits,
                   assemble,result,lookup,key,get,summary,find,mode)

def parse(req):
    require(type(req) is str and req.isascii() and len(req)<=2048 and
            not re.search(r'[^ -~]',req),'Short ASCII requests only')
    fields=req.split()
    require(len(fields)==5 and fields[0]=='tag' and
            (fields[1]=='*' or re.fullmatch(r'0|[1-9][0-9]{0,2}',fields[1])) and
            re.fullmatch(r'0|[1-9][0-9]{0,3}',fields[2]),'Expected tag total-or-* index old new')
    a,b=map(numbers,fields[3:])
    k=None if fields[1]=='*' else int(fields[1])
    i=int(fields[2])
    require(1<=len(a)<=9 and len(b)==len(a)+2,'Use 1–9 old groups and two additional new bins')
    require(max(sum(a),sum(b),k or 0)<=64 and i<=4095,'Use up to 64 cases, total 0–64, page 0–4095')
    s=summarize(a,b)
    require(s['kind']=='fits','These reports cannot share a ledger. Recheck with Two more reviewers.')
    require(sum(s['room'])<=15,'Use at most 15 available singles in the concrete proof path')
    return a,b,k,i

def query(a,b,k,i):
    return f'tag {mode(k)} {i} {csv(a)} {csv(b)}'

def programs(d):return [build(d,i) for i in (0,3)],build(d,3,'twomore')

def trial(progs,req):
    a,b,k,i=parse(req)
    pair,prior=progs
    p=summarize(a,b)
    low,high=p['low'],p['high']
    old=previous.select(a,b,p,k if k is not None else low)
    compare([prior],[(previous.query(a,b,low if k is None else k),previous.display(old))])
    r=p['room']
    j=None if k is None else k-low
    n=count(r,j)
    out=dict(request=query(a,b,k,i),low=low,high=high,room=r,total=k,index=i,
             count=n,width=bits(n),full=count(r,None),full_width=bits(count(r,None)))
    batch=[summary(r)]
    if j is None or j>=0:batch.append((get(r,j,i),result(r,j,i)))
    if not n:out.update(status='empty')
    elif i>=n:out.update(status='outside')
    else:
        z=lookup(r,j,i)
        s,t,d=assemble(a,b,p,z)
        require(k is None or sum(d)==k,'wrong total')
        batch.append((key(r,j,z),result(r,j,i)))
        out.update(status='page',trades=z,stays=s,singles=t,doubles=d,actual=sum(d),
                   binary=bin(i)[2:].zfill(bits(n)) if n>1 else '')
    compare(pair,batch)
    require((n>0)==(k is None or low<=k<=high),'interval mismatch')
    return out

def samples():
    return ['tag * 29 7,2,6,2,6 1,4,6,3,4,4,1','tag 6 9 7,2,6,2,6 1,4,6,3,4,4,1',
            'tag 1 1 2,1,2 0,2,1,2,0','tag 0 0 2,1,2 0,2,1,2,0',
            'tag 2 0 2,1,2 0,2,1,2,0','tag 1 2 2,1,2 0,2,1,2,0',
            'tag * 5 1,1,1,1,1 0,1,1,1,1,1,0','tag 0 0 1 0,0,1','tag * 0 0 0,0,0',
            'tag 2 0 2,2 0,2,2,0','tag * 1 1,0,1 0,1,0,1,0']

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
    def row(name,values):
        body='['+(', ' if lean else ';').join(map(str,values))+']'
        out.append(f'def {name} : Row := {body}' if lean else f'Definition {name} : Row := {body}.')
    for j,r in enumerate(rows):
        a,b,k,i=parse(r['request'])
        n=len(a)
        old,new,d,z,s,t,f=[f'{name}{j}' for name in ['oldRow','newRow','room','trades','stays','single','twice']]
        table(old,a);table(new,b);row(d,r['room'])
        args=f'{n} {old} {new}'
        l,u=r['low'],r['high']
        def width(prefix,q,c,w):
            stmt=join.join([f'Count {d} {q}={c}',f'{c}>0',f'Taggable {d} {q} {w}',
                            f'({w}=0'+(' ∨ ' if lean else ' \\/ ')+no+f'Taggable {d} {q} ({w}-1))'])
            proof(f'{prefix}_{j}',stmt,f'countCheck {d} {q} {c} {w}'+refl*4)
        proof(f'fit_{j}',f'TwoMore.Fits {args}',f'fitCheck {args}'+refl*3)
        proof(f'input_{j}',join.join([f'stock {args}={d}',f'Low {args}={l}',f'High {args}={u}']),
              f'sourceCheck {args} {d} {l} {u}'+refl*3)
        width('full',0,r['full'],r['full_width'])
        if r['status']=='empty':
            proof(f'empty_{j}',no+f'Occurs {args} {k}',f'excludeCheck {args} {k}'+refl)
            continue
        q=0 if k is None else k-l+1
        if k is not None:
            stmt=('∀' if lean else 'forall')+f' f,SameTotal {args} {q} f{iff}Amount {n} f={k}'
            proof(f'total_{j}',stmt,f'modeCheck {args} {l} {k-l} {k}'+refl*2)
            width('group',q,r['count'],r['width'])
        if r['status']=='outside':
            proof(f'outside_{j}',no+f'({i}<Count {d} {q})',f'outsideCheck {d} {q} {i}'+refl)
            continue
        row(z,r['trades'])
        table(s,r['stays']);table(t,r['singles']);table(f,[0,*r['doubles']])
        chosen=join.join([f'{i}<Count {d} {q}',f'page (Catalog {d} {q}) {i}={z}',f'Admits {d} {q} {z}',
                          f'Matches {n} {f} (Named {args} {z})',
                          f'SameTotal {args} {q} (Named {args} {z})'])
        proof(f'page_{j}',chosen,f'chosenCheck {args} {d} {q} {i} {z} {f} fit_{j}'+refl*4)
        v=r['actual']
        proof(f'ledger_{j}',join.join([f'Ledger {args} {s} {t} {f}',f'Amount {n} {f}={v}',f'Occurs {args} {v}']),
              f'claimCheck {args} {s} {t} {f} {v}'+refl*6)
    return '\n'.join(out)+'\n'

def all_names(rows):
    out=['allTests_iff','fitCheck','claimCheck','sourceCheck','modeCheck','countCheck',
         'chosenCheck','excludeCheck','outsideCheck','seventeenCheck']
    for i,r in enumerate(rows):
        names=['fit','input','full']
        if r['status']=='empty':names.append('empty')
        else:
            if r['total'] is not None:names+=['total','group']
            names+=['outside'] if r['status']=='outside' else ['page','ledger']
        out.extend(f'{name}_{i}' for name in names)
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
        for item in rows:print(item['request'],'=>',item['status'],item['count'],item['width'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(rows[i])
            b.update(change)
            return b
        controls=[
            ('wrong single pool',tweak(0,room=[3,3,3,2,4]),'sourceCheck'),
            ('drop one full page',tweak(0,full=34),'countCheck'),
            ('shrink full width',tweak(0,full_width=5),'countCheck'),
            ('overspend one bit',tweak(2,width=2),'countCheck'),
            ('charge the sole survivor',tweak(3,width=1),'countCheck'),
            ('wrong count for known total',tweak(1,count=9),'countCheck'),
            ('exchange valid ledgers within one total',tweak(1,trades=[0,0,0,2,0]),'chosenCheck'),
            ('reuse full index in subset',tweak(1,request='tag 6 29 7,2,6,2,6 1,4,6,3,4,4,1'),'chosenCheck'),
            ('raise an old count',tweak(2,stays=[1,0,1]),'claimCheck'),
            ('exclude an admitted total',tweak(2,status='empty'),'excludeCheck'),
            ('exclude the last page',tweak(2,status='outside'),'outsideCheck')]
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
