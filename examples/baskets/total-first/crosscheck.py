"""Generate and check deadline receipts at concrete, bounded sizes."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import evaluate,describe,show,binary,request,packet,observe,compare,build,csv,bits
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def number(s):
    require(re.fullmatch(r'0|[1-9][0-9]{0,2}',s),'Short nonnegative decimal expected')
    return int(s)

def parse(line):
    require(type(line) is str and line.isascii() and len(line)<=1024 and
            not re.search(r'[^ -~]',line),'Short ASCII request expected')
    f=line.split()
    require(len(f)==6 and f[0]=='first','Use first width sizes deadlines group index')
    b=number(f[1])
    c,t=(tuple(number(x) for x in r.split(',')) for r in f[2:4])
    i,x=map(number,f[4:])
    require(1<=len(c)<=10 and len(c)==len(t),'Use 1–10 matching entries')
    require(1<=min(c) and max(c)<=128 and b<=10 and max(t)<=10,'Proof limits exceeded')
    require(i<len(c) and x<c[i],'Choose an actual group and ledger')
    require(max(bits(a)+d for a,d in zip(c,t))<=10,'Proof search cutoff exceeds ten bits')
    require(evaluate(c,t,b)['bill']<=4095,'Proof charge exceeds 4095')
    return c,t,b,i,x

def query(c,t,b,i,x):return f'first {request(c,t,b)} {i} {x}'

def programs(d):return [build(d,i) for i in (0,3)]

def trial(progs,line):
    c,t,b,i,x=parse(line)
    r=evaluate(c,t,b)
    inp=request(c,t,b)
    batch=[('plan '+inp,describe(r)),(f'write {inp} {i} {x}',packet(r,i,x))]
    if r['status']=='fit':
        pre,tail,msg=packet(r,i,x).split()[1:]
        seen=binary(msg)
        trace=[observe(r,seen[:k]) for k in range(b+1)]
        batch.extend((f"read {inp} {seen[:k] or '-'}",reply) for k,reply in enumerate(trace))
        d=len(binary(pre))
        require(trace[-1]==f'ledger {i} {d} {x}' and
                all(a=='wait' for a in trace[:d]) and all(a==f'total {i} {d}' for a in trace[d:-1]),
                'Stop not reproduced')
        r.update(head_values=tuple(int(binary(p) or '0',2) for p in r['head']),
                 word=int(seen or '0',2),depth=d,packet=msg,prefix=pre,suffix=tail,trace=trace)
    compare(progs,batch)
    return dict(origin=query(c,t,b,i,x),group=i,index=x,**r)

def samples():
    return ['first 6 1,4,10,12,8 3,3,3,3,3 2 9','first 5 1,4,10,12,8 3,3,3,3,3 2 9',
            'first 3 1,4,3 3,3,3 1 2','first 4 1,4,3 4,4,4 2 2',
            'first 3 4,2,2 1,2,2 0 3','first 3 4,2,2 2,1,2 1 1',
            'first 6 1,2,3 1,1,1 2 2','first 0 1 0 0 0','first 3 5 0 0 4',
            'first 5 1,6,10,4 3,3,3,3 2 5','first 5 1,6,10,4 2,2,2,2 2 5',
            'first 4 1,1,1,1 2,2,2,2 3 0','first 1 1,1 1,1 1 0',
            'first 3 1,2,1 2,2,2 1 1','first 8 11,3,4 2,3,1 1 1']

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
        c,t,b,i,x=parse(r['origin'])
        n=len(c)
        counts,limits,tail,heads=[f'{name}{j}' for name in ('counts','limits','widths','codes')]
        table(counts,c);table(limits,t)
        arg=f'{n} {b} {counts} {limits}'
        stem=f'{n} {counts} {limits}'
        proof(f'positive_{j}',f'Positive {n} {counts}',f'positiveCheck {counts} {n}'+refl)
        proof(f'bill_{j}',f'Bill {arg}={r["bill"]}{join}Cutoff {stem}={r["cut"]}',
              f'billCheck {arg} {r["bill"]} {r["cut"]}'+refl*2)
        m=r['minimum']
        if m is None:
            proof(f'lower_{j}',no+f'Ever {stem}',f'neverCheck {stem} positive_{j}'+refl)
        else:
            cmd=(f'zeroCheck {stem} positive_{j}'+refl if m==0 else
                 f'minCheck {n} {m-1} {counts} {limits} positive_{j}'+refl*2)
            proof(f'lower_{j}',f'Pay {n} {m} {counts} {limits}',cmd)
        if r['status']!='fit':
            proof(f'fail_{j}',no+f'Possible {arg}',f'overCheck {arg}'+refl)
            continue
        table(tail,r['tails']);table(heads,r['head_values'])
        layout=f'{arg} {tail} {heads}'
        proof(f'fits_{j}',f'Possible {arg}',f'liveCheck {arg} positive_{j}'+refl)
        proof(f'code_{j}',f'Code {layout}',f'codeCheck {layout} fits_{j}'+refl*2)
        v=r['word'];d=r['depth']
        all_='∀' if lean else 'forall'
        arr='→' if lean else '->'
        stmt=join.join([f'{v}<power {b}',f'{d}{le}{limits} {i}',f'Head {tail} {i} {v}={heads} {i}',
                        f'Tail {tail} {i} {v}={x}',
                        f'({all_} j,j<{n} {arr} (Head {tail} j {v}={heads} j{iff}{i}=j))',
                        f'({all_} y,y<{counts} {i} {arr} Head {tail} {i} (Word {tail} {heads} {i} y)={heads} {i})'])
        proof(f'word_{j}',stmt,f'packetCheck {layout} {i} {x} {v} {d} code_{j}'+refl*4)
    return '\n'.join(out)+'\n'

def all_names(rows):
    out=['allTests_iff','positiveCheck','billCheck','liveCheck','zeroCheck','minCheck',
         'neverCheck','overCheck','codeCheck','packetCheck','decodeCheck']
    for i,r in enumerate(rows):
        names=['positive','bill','lower']+(['fits','code','word'] if r['status']=='fit' else ['fail'])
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
        for item in rows:print(item['origin'],'=>',item['status'],item.get('packet','-'),item['minimum'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(rows[i])
            b.update(change)
            return b
        controls=[
            ('forget one reserved word',tweak(0,bill=55),'billCheck'),
            ('use an earlier cutoff',tweak(0,cut=6),'billCheck'),
            ('budget five instead of six',tweak(0,minimum=5),'minCheck'),
            ('overprice this scheme',tweak(0,minimum=7),'minCheck'),
            ('ignore a deadline',tweak(5,minimum=3),'minCheck'),
            ('claim never on a feasible case',tweak(2,minimum=None),'neverCheck'),
            ('promise relief by adding bits',tweak(6,minimum=7),'minCheck'),
            ('shorten one tail',tweak(0,tails=[2,3,4,4,3]),'codeCheck'),
            ('give the same prefix twice',tweak(0,head_values=[4,5,0,0,6]),'codeCheck'),
            ('change the ledger',tweak(0,word=8),'packetCheck'),
            ('stop after one bit',tweak(0,depth=1),'packetCheck'),
            ('deny an accepted plan',tweak(0,status='over'),'overCheck')]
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
