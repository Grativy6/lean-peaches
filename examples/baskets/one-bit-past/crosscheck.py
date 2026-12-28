"""Produce and replay concrete fixed-reader statements for a supplied message matrix."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil
from check import (audit,binary,build,charge,compare,csv,desk,altered,packed,
                   quote,quote_line,read_line,result)
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def number(s):
    require(re.fullmatch(r'0|[1-9][0-9]?',s),'Expected an unsigned number with no padding')
    return int(s)

def parse(req):
    require(type(req) is str and req.isascii() and len(req)<=4096 and
            not re.search(r'[^ -~]',req),'Short ASCII request expected')
    f=req.split()
    require(len(f)==4 and f[0]=='read','Use read width read-length group-words')
    b,k=map(number,f[1:3])
    require(k<=b<=7 and k<=4,'Read at most four bits of at most seven bits for a concrete proof')
    xs=f[3].split(';')
    require(1<=len(xs)<=7,'Use one through seven groups')
    rows=[]
    for row in xs:
        words=row.split(',')
        require(len(words)<=16 and all((b==0 and x=='-') or
                (len(x)==b and x and set(x)<=set('01')) for x in words),'Every complete word has the requested width')
        rows.append(tuple(int(x,2) if b else 0 for x in words))
    require(sum(map(len,rows))<=40,'At most forty ledgers in the concrete proof path')
    return tuple(rows),b,k

def programs(d):return [build(d,i) for i in (0,3)]

def trial(progs,line):
    groups,b,k=parse(line)
    c=tuple(map(len,groups))
    low=charge(c,b,k)
    report=audit(groups,b,k)
    cmd=read_line(groups,b,k)
    compare(progs,[(cmd,result(report)),(quote_line(c,b,k),quote(low))])
    s=1<<(b-k)
    needs=tuple((x+s-1)//s for x in c)
    owners=[0]*(1<<k)
    back=[0]*(1<<b)
    words={}
    known={}
    clash=None
    for i,row in enumerate(groups):
        for x,v in enumerate(row):
            j,y=known.get(v//s,(i,x))
            if i!=j and not clash:clash=(j,i,y,x)
            if v in words and report['status']=='duplicate':
                j,y=words[v]
                clash=(j,i,y,x)
            owners[v//s]=i
            back[v]=x
            known[v//s]=(i,x)
            words[v]=(i,x)
    record=dict(request=cmd,**low,needs=needs)
    if report['status']=='audit':
        require(clash is None,'unexpected shared heading')
        return dict(**record,**{q:report[q] for q in ('status','used','profile','actual')},owner=owners,back=back)
    require(clash is not None,'missing conflict')
    return dict(**record,status=report['status'],clash=clash)

def samples(old):
    v=desk(old)
    return [read_line(v,6,3),read_line(altered(v,5),6,3),read_line(desk(old,7),7,3),
            read_line(v,6,2),read_line(v,6,4),read_line(((0,0),(4,5)),3,1),
            read_line(((0,1),(2,3)),3,1),read_line(((0,),),0,0),
            read_line(((1,2,3),(7,8),(12,13)),4,2),
            read_line(((1,2,3),(4,5),(12,13)),4,2),read_line(((0,1,2,3),),2,2),
            read_line(((0,1,2,3),),2,0),read_line(((0,1,2,3),(4,5,6,7)),3,1),
            read_line(((0,),(1,)),2,0)]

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
    def matrix(name,rows):
        sep=', ' if lean else ';'
        data='['+sep.join('['+sep.join(map(str,r))+']' for r in rows)+']'
        out.append(f'def {name} (i j : Nat) : Nat := (({data}[i]?.getD [])[j]?).getD 0' if lean else
                   f'Definition {name} (i j : nat) := nth j (nth i {data} []) 0.')
    all_='∀' if lean else 'forall'
    some='∃' if lean else 'exists'
    arr='→' if lean else '->'
    for j,r in enumerate(rows):
        groups,b,k=parse(r['request'])
        n,h,s=len(groups),1<<k,1<<(b-k)
        c,w,need,risk,owner,back,profile=[f'{name}{j}' for name in
           ['counts','words','needed','risk','who','which','actual']]
        table(c,list(map(len,groups)));table(need,r['needs']);table(risk,r['by_group'])
        matrix(w,groups)
        arg=f'{n} {h} {s} {c}'
        letters=f'Letters {arg} (Early {s} {w}) (Late {s} {w})'
        low,d=r['minimum'],r['need']
        proof(f'positive_{j}',f'LiveGroups {n} {c}',f'positiveCheck {c} {n}'+refl)
        stmt=join.join([f'power {k}={h}',f'power ({b}-{k})={s}',f'Demand {n} {s} {c}={d}',f'Floor {n} {s} {c}={low}',
           f'({all_} i,i<{n} {arr} Need {s} ({c} i)={need} i{join}Loss {s} ({c} i)={risk} i)',
           f'(Binary {n} {b} {k} {c}{iff}{d}{le}{h})',
           f'({all_} u v,Letters {arg} u v {arr} {low}{le}Seen {n} {c} u)'])
        proof(f'limits_{j}',stmt,f'boundCheck {n} {b} {k} {h} {s} {c} {d} {low} {need} {risk} positive_{j}'+refl*7)
        if r['fits']:
            stmt=join.join([f'Letters {arg} (Give {s} {c}) (Keep {s})',
                f'Seen {n} {c} (Give {s} {c})={low}',f'Heads {n} {h} (Packed {s} {c})={d}'])
            proof(f'fit_{j}',stmt,f'packingCheck {arg} {d} {low} positive_{j}'+refl*4)
        else:
            proof(f'fit_{j}',no+f'({some} u v,Letters {arg} u v)',f'overCheck {arg}'+refl*2)
        if r['status']=='audit':
            table(owner,r['owner']);table(back,r['back']);table(profile,r['profile'])
            proof(f'book_{j}',letters,f'tableCheck {arg} {w} {owner} {back} positive_{j}'+refl)
            used,total=r['used'],r['actual']
            stmt=join.join([f'Report {arg} (Loads {c} (Early {s} {w}))',f'Heads {n} {h} (Loads {c} (Early {s} {w}))={used}',
                     f'Seen {n} {c} (Early {s} {w})={total}',
                     f'({all_} i,i<{n} {arr} Differences ({c} i) (Early {s} {w} i)={profile} i)'])
            proof(f'obs_{j}',stmt,f'resultCheck {arg} {w} {used} {total} {profile} book_{j}'+refl*3)
        else:
            ij=' '.join(map(str,r['clash']))
            proof(f'book_{j}',no+letters,f'conflictCheck {arg} {w} {ij}'+refl*6)
    return '\n'.join(out)+'\n'

def all_names(rows):
    out=['allTests_iff','positiveCheck','boundCheck','packingCheck','overCheck','tableCheck','resultCheck','conflictCheck']
    for i,r in enumerate(rows):
        names=['positive','limits','fit','book']
        if r['status']=='audit':names+=['obs']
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
        old=build(d,3,True)
        rows=[trial(progs,s) for s in samples(old)]
        for item in rows:print(item['width'],item['read'],item['status'],item.get('actual','-'),item['minimum'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(rows[i])
            b.update(change)
            return b
        controls=[
           ('ignore one separated pair',tweak(0,actual=47),'resultCheck'),
           ('call the even split optimal',tweak(1,actual=48),'resultCheck'),
           ('report the same aggregate under wrong groups',tweak(0,profile=[0,0,32,16,0]),'resultCheck'),
           ('force an extra exposure',tweak(0,minimum=49),'boundCheck'),
           ('overstate header use',tweak(0,used=8),'resultCheck'),
           ('miss the last header',tweak(0,need=6),'boundCheck'),
           ('discard a remainder',tweak(0,needs=[1,1,1,2,1]),'boundCheck'),
           ('move an observed group',tweak(0,owner=[0]*8),'tableCheck'),
           ('forget local page positions',tweak(0,back=[0]*64),'tableCheck'),
           ('reject a feasible budget',tweak(0,fits=False),'overCheck'),
           ('promise an impossible arrangement',tweak(3,fits=True),'packingCheck'),
           ('claim conflict against the same ledger',tweak(6,clash=[0,0,0,0]),'conflictCheck')]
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
