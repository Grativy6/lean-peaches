"""Replay actual reduced layouts and exact counts from two submitted rows."""
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import re,shutil
from verify import ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ,common
from check import agree,build,csv,profile,compute,table,manuals,cards,mapping,transfer,verify_map,edges,recover

def number(s):
    require(re.fullmatch(r'[1-9][0-9]?',s),'Use unpadded positive integers')
    return int(s)

def parse(line):
    require(type(line) is str and line.isascii() and len(line)<=256 and
            not re.search(r'[^ -~]',line),'Short ASCII request expected')
    f=line.split()
    require(len(f)==4 and f[0]=='compare','Use compare allowance layoutA layoutB')
    k=number(f[1])
    require(4<=k<=10,'Use allowances 4 through 10 in an individual proof')
    a,b=[tuple(map(number,x.split(','))) for x in f[2:]]
    require(min(a+b)>=2 and sum(a)==sum(b)==2*k+1,'Each path must have at least two drawers and each row must have size 2k+1')
    return k,a,b

def query(k,a,b):return f'compare {k} {csv(a)} {csv(b)}'

def programs(d):return [build(d,o) for o in (0,3)]

def trial(progs,line):
    k,a,b=parse(line)
    n=2*k+1
    line=query(k,a,b)
    response,counts,grid=agree(progs,[line,f'count {k}',f'table {k}'])
    orders,number,width=profile(k,*compute(k))
    require(counts==f'counts {orders} {number} {width}','count drift')
    cells=tuple(tuple(map(int,x.split(','))) for x in grid.split(';'))
    require(cells==table(n),'table drift')
    stock=manuals(k)
    require(len(stock)==number,'enumerated manual count')
    report=dict(request=line,status=response.split()[0],k=k,n=n,plans=orders,classes=number,bits=width,grid=cells)
    rows=[]
    for v in (a,b):
        code=tuple(sorted(v))
        entry=dict(parts=v,odd=sum(x%2 for x in v))
        if entry['odd']>=3:
            index=stock.index(code)
            entry.update(key=code,index=index)
            require(agree(progs,[f'manual {k} {index}',f'site {k} {csv(v)}'])==
                    [f'manual {index} {csv(code)}']*2,'rank')
            vs=list(cards(v,k))
            require(recover(n,vs)==set(edges(v)),'lamp reconstruction failed')
            entry.update(histogram=sorted(Counter(x.bit_count() for x in vs).items()))
        else:require(entry['odd']==1 and code not in stock,'one-odd case')
        rows.append(entry)
    report.update(sites=rows)
    f=response.split()
    if any(x['odd']==1 for x in rows):
        require(response=='one-odd','cannot compare')
    elif sorted(a)==sorted(b):
        m=mapping(a,b)
        require(response==f"same {rows[0]['index']} {csv([i+1 for i in m])}",'different mapping')
        verify_map(a,b,m)
        require(transfer(m,cards(a,k))==set(cards(b,k)),'some cards changed')
        report.update(forward=[i+1 for i in m],back=[m.index(j)+1 for j in range(n)])
    else:
        x=min(d for d in set(a+b) if a.count(d)!=b.count(d))
        require(response==f"different {rows[0]['index']} {rows[1]['index']} {x} {a.count(x)} {b.count(x)}",'witness')
        report.update(length=x,left=a.count(x),right=b.count(x))
    return report

def samples():
    return ['compare 5 3,3,3,2 2,3,3,3','compare 5 3,3,3,2 3,3,5',
            'compare 4 3,3,3 3,3,3','compare 5 2,9 3,3,5','compare 5 11 2,9',
            'compare 8 3,5,2,2,5 2,3,5,5,2','compare 10 3,9,9 5,5,11',
            'compare 10 3,9,9 9,3,9','compare 8 3,3,3,3,5 5,3,3,3,3']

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
    sep=', ' if lean else ';'
    def nums(v):return '['+sep.join(map(str,v))+']'
    def row(n,v):
        data=nums(v)
        out.append(f'def {n} : Row := {data}' if lean else f'Definition {n} : Row := {data}.')
    def grid(n,values):
        data='['+sep.join(nums((0,)+tuple(xs)) for xs in values)+']'
        out.append(f'def {n} (i j : Nat) : Nat := (({data}[i]?.getD [])[j]?).getD 0' if lean else
                   f'Definition {n} (i j : nat) := nth j (nth i {data} []) 0.')
    for k in sorted({v['k'] for v in rows}):
        r=next(v for v in rows if v['k']==k)
        n=r['n']
        tag=f'panel{k}'
        grid(tag,r['grid'])
        proof(f'grid_{k}',f'Table {n} {tag}',f'tableCheck {n} {tag}'+refl)
        a,b,w=r['classes'],r['plans'],r['bits']
        either=' ∨ ' if lean else ' \\/ '
        stmt=join.join([f'Manuals {k}={a}',f'Layouts {k}={b}',f'CanLabel (Manuals {k}) (power {w})',
                        f'({w}=0{either}{no}CanLabel (Manuals {k}) (power ({w}-1)))'])
        proof(f'count_{k}',stmt,f'countCheck {k} {tag} {a} {b} {w} grid_{k}'+refl*5)
    for j,r in enumerate(rows):
        k,n=r['k'],r['n']
        a,b=f'leftRow{j}',f'rightRow{j}'
        for side,(name,entry) in enumerate(zip([a,b],r['sites'])):
            t=f'site_{j}_{side}'
            row(name,entry['parts'])
            if entry['odd']==1:
                proof(t,no+f'member (Wins off {k}) {name}',f'refusalCheck {k} {name}'+refl)
            else:
                code=f'key{j}_{side}'
                row(code,entry['key'])
                stmt=join.join([f'member (Wins off {k}) {name}',f'member (Wins lit {k}) {code}',f'Reorder {name} {code}'])
                proof(t,stmt,f'siteCheck {k} {name} {code}'+refl*4)
        if r['status']=='same':
            p,q=f'direct{j}',f'inverse{j}'
            table(p,[i-1 for i in r['forward']]);table(q,[i-1 for i in r['back']])
            def ok(s):return f'site_{j}_{s}.1' if lean else f'(proj1 site_{j}_{s})'
            proof(f'match_{j}',f'Reorder {a} {b}',f'equalCheck {k} {a} {b} {ok(0)} {ok(1)}'+refl)
            stmt=f'Carries {n} {k} {a} {b} {p} {q}{join}Carries {n} {k} {b} {a} {q} {p}'
            proof(f'move_{j}',stmt,f'mapCheck {n} {k} {a} {b} {p} {q}'+refl*2)
        elif r['status']=='different':
            d,x,y=r['length'],r['left'],r['right']
            stmt=join.join([f'copies {d} {a}={x}',f'copies {d} {b}={y}',no+f'Reorder {a} {b}'])
            proof(f'miss_{j}',stmt,f'differenceCheck {a} {b} {d} {x} {y}'+refl*3)
    return '\n'.join(out)+'\n'

def all_names(rows):
    out=['allTests_iff','tableCheck','countCheck','siteCheck','differenceCheck','equalCheck',
         'refusalCheck','mappingCheck','transferCheck','mapCheck']
    for k in sorted(set(r['k'] for r in rows)):
        out.extend([f'grid_{k}',f'count_{k}'])
    for i,r in enumerate(rows):
        out.extend([f'site_{i}_0',f'site_{i}_1'])
        if r['status']=='same':out.extend([f'match_{i}',f'move_{i}'])
        if r['status']=='different':out.append(f'miss_{i}')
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
        for item in rows:print(item['request'],'=>',item['status'],item['classes'],item['plans'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(rows[i])
            b.update(change)
            return b
        wrong=copy.deepcopy(rows[0])
        wrong['sites'][0]['key']=[3,3,3,2]
        wrong_grid=[list(v) for v in rows[0]['grid']]
        wrong_grid[-1][0]+=1
        controls=[
            ('add an ordinary partition',tweak(0,grid=wrong_grid),'tableCheck'),
            ('identify different manuals',tweak(0,classes=1),'countCheck'),
            ('add one layout',tweak(0,plans=8),'countCheck'),
            ('reserve two bits instead of one',tweak(0,bits=2),'countCheck'),
            ('forget to sort',wrong,'siteCheck'),
            ('duplicate a destination',tweak(0,forward=[3,3,*rows[0]['forward'][2:]]),'mapCheck'),
            ('use a bijection that breaks a lamp',tweak(0,forward=[4,3,*rows[0]['forward'][2:]],
                back=[10,11,2,1,*rows[0]['back'][4:]]),'mapCheck'),
            ('change the distinguishing multiplicity',tweak(1,left=0),'differenceCheck'),
            ('claim the tied histogram has three equal blocks',tweak(6,right=1),'differenceCheck')]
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
