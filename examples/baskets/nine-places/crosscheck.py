"""Tie compiled requests to the nine canonical policies and the tenth counterexample."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil
from verify import ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ,common
from check import agree,build,event,PAIR,IDS,SINGLES

def parse(line):
    require(isinstance(line,str) and re.fullmatch('event (?:[1-9]|10) [1-7][1-7K] [A-H]',line),'Use event PLAN PAIR ORDER for plans 1 through 10.')
    _,n,p,i=line.split()
    require(p in PAIR,'Use a pair in descending order, with K last.')
    return int(n),p,IDS.index(i)

def programs(d):return [build(d,o) for o in (0,3)]

def many(progs,lines):
    data=[parse(line) for line in lines]
    result=[]
    def nums(q):return [] if q=='-' else list(map(int,q))
    for line,(n,p,i),v in zip(lines,data,agree(progs,lines),strict=True):
        require(v==event(n,p,i),'Rust disagrees with the direct oracle')
        e,z,g,c,private,answer=v.split()
        result.append(dict(request=line,number=n,fault=p,order=IDS[i],index=int(e),wire=z,
              weight=int(g),origins=list(c),private=nums(private),privateReply=nums(answer)))
    return result

def examples():
    return {'extra-a':'event 1 54 A','extra-h':'event 1 54 H','silent':'event 9 76 A',
            'triple':'event 5 76 B','first':'event 1 64 A','check':'event 10 2K D',
            'tenth':'event 10 76 A','middle':'event 10 75 B'}

def universe():
    lines=[]
    for n in range(1,11):
        for i,x in enumerate(IDS):
            r=0 if n==10 else 1+((n-1)//3 if i==0 else (n-1)%3)
            p=SINGLES[i][r] if n<10 or 0<i<7 else '54'
            lines.extend([f'event {n} 76 {x}',f'event {n} {p} {x}'])
    return lines+['event 1 64 A','event 10 2K D']

def render(rows,lean):
    out=[(ROOT/'proof'/('Reader.lean' if lean else 'Reader.v')).read_text().rstrip()]
    sep=', ' if lean else ';'
    refl=' rfl' if lean else ' eq_refl'
    def nums(xs):return '['+sep.join(map(str,xs))+']'
    def bits(s):return nums('true' if x=='1' else 'false' for x in s)
    for i,r in enumerate(rows):
        ids=nums(IDS.index(k) for k in r['origins'])
        n=r['number']
        a,b=divmod(n-1,3)
        desk=f"(Nine {a+1} {b+1})" if n<10 else 'LargeDesk'
        slot=' (by unfold UnitSlot both ltN; decide)' if lean else ' ltac:(split; repeat constructor)'
        cert=f' (cappedExample {a+1} {b+1}'+slot*2+')' if n<10 else (' tenth_law.1' if lean else ' (proj1 tenth_law)')
        w=f"{desk} {IDS.index(r['order'])} {r['index']} {nums(r['fault'].replace('K','0'))} {bits(r['wire'])} {r['weight']} {ids} "
        w+=' '.join(nums(r[k]) for k in ['private','privateReply'])
        if lean:
            out.append(f'theorem case_{i} : checkedEvent {w} := by\n  exact certify {w}'+refl*9+cert)
        else:
            out.append(f'Theorem case_{i} : checkedEvent {w}.\nProof. exact (certify {w}'+refl*9+cert+'). Qed.')
    return '\n'.join(out)+'\n'

def all_names(rows):return ['cappedExample']+[f'case_{i}' for i in range(len(rows))]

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
    (d/'Detail.v').write_text('Require Tables.\n'+''.join('Print Assumptions Tables.'+k+'.\n' for k in names+['certify']))
    proof=run(d,'rocq','c','-q','Detail.v')
    require(proof.count('Closed under the global context')==len(names)+1 and 'Axioms:' not in proof,proof)
    run(d,'rocqchk','-silent','Tables')
    print('PASS Rocq receipt and dependency check',digest(d/'Tables.v'),flush=True)

if __name__=='__main__':
    import copy
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        rows=many(progs,universe())
        require(len(rows)==len({item['request'] for item in rows})==162,'coverage')
        demo=many(progs,list(examples().values()))
        for item in demo:print(item['request'],'=>',item['wire'],item['origins'],item['private'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(demo[i])
            b.update(change)
            return b
        controls=[
            ('remove extra questions on A',tweak(0,private=[]),'certify'),
            ('suppress the order H mask',tweak(1,wire='11110010'),'certify'),
            ('charge 76 once',tweak(2,weight=1),'certify'),
            ('change a triple tie break',tweak(3,private=[1,2]),'certify'),
            ('reverse the pair',tweak(1,fault='45'),'certify'),
            ('drop K',tweak(5,wire='0110110'),'certify'),
            ('hide source C',tweak(4,origins=['A','D']),'certify'),
            ('move the selected slot',tweak(0,number=4),'certify'),
            ('move the tenth to the grid',tweak(6,number=1),'certify'),
            ('alter a reply',tweak(0,privateReply=[0,0]),'certify'),
            ('change source at the same arrival',tweak(5,order='A'),'certify'),
            ('change the physical index',tweak(4,index=0),'certify')]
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
