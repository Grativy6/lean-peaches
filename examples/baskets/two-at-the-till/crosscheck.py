"""Compare compiled results with exact lists of every possible answer from both proof readers."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil
from verify import ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ,common
from check import agree,build,buckets,history,mask,windows,tri

def parse(line):
    require(type(line) is str and line.isascii() and len(line)<=30,'Short ASCII request')
    fields=line.split(' ')
    require(len(fields)==5 and fields[0]=='pair' and
          all(re.fullmatch(r'0|[1-9][0-9]?',s) for s in fields[1:]),'Use pair k total lower higher')
    k,t,a,b=map(int,fields[1:])
    require(2<=k<=8 and 1<=a<b<=k,'Choose 2 to 8 lines and two increasing weights within the schedule.')
    return k,t,a,b

def programs(d):return [build(d,o) for o in (0,3)]
def trial(progs,line):
    k,t,a,b=parse(line)
    bits,answer=agree(progs,[f'test {k} {t}',line])
    require(bits==windows(k,t),'visibility')
    words=history(k).get(t,[])
    expected=buckets(words,a,b)
    actual=['0:-']*4 if answer=='none' else answer.split()
    require(len(actual)==4 and (answer=='none')==(not words),'bill validity')
    groups=[]
    for i,(z,strings) in enumerate(zip(actual,expected)):
        count,view=z.split(':')
        require(int(count)==len(strings) and view==mask(strings),'count or mask')
        queries=[f'pick {k} {t} {a} {b} {i} {j}' for j in range(len(strings))]
        paths=agree(progs,queries) if queries else []
        require(paths==strings,'witness order')
        groups.append(dict(p=i%2,q=i//2,count=int(count),marks=view,paths=paths))
    return dict(request=line,k=k,t=t,a=a,b=b,status='possible' if words else 'impossible',
        solo=bits.startswith('fit 1'),duo=bits.endswith(' 1'),cells=groups,all_paths=words)

def examples():
    return {'two-yes':'pair 7 42 6 7','balanced':'pair 7 42 1 2','edge':'pair 7 41 5 7',
       'other':'pair 7 43 4 6','one-away':'pair 7 40 6 7','exception':'pair 4 14 2 4',
       'four':'pair 4 15 2 4','small':'pair 3 9 1 3','first':'pair 2 4 1 2',
       'large':'pair 8 54 5 8','wrong':'pair 7 57 1 2','low':'pair 7 28 1 6'}

def render(rows,lean):
    out=[(ROOT/'proof'/('Reader.lean' if lean else 'Reader.v')).read_text().rstrip()]
    sep=', ' if lean else ';'
    refl=' rfl' if lean else ' eq_refl'
    def nums(xs):return '['+sep.join(map(str,xs))+']'
    def arr(words):return nums([nums(word) for word in words])
    def proof(name,stmt,cmd):
        out.append(f'theorem {name} : {stmt} := by\n  exact {cmd}' if lean else
                   f'Theorem {name} : {stmt}.\nProof. exact ({cmd}). Qed.')
    for i,r in enumerate(rows):
        data=arr(r['all_paths'])
        out.append(f'def archive{i} : History := {data}' if lean else f'Definition archive{i} : History := {data}.')
        args=' '.join(str(r[k]) for k in ('k','t','a','b'))
        flags=' '.join(str(r[k]).lower() for k in ('solo','duo'))
        witness=f'{args} {flags} archive{i}'
        proof(f'case_{i}','verdict '+witness,'certify '+witness+refl*4)
        for j,cell in enumerate(r['cells']):
            p=nums([] if cell['marks']=='-' else [2 if v=='?' else int(v) for v in cell['marks']])
            h=arr(cell['paths'])
            arg=args+' '+' '.join(str(cell[q]) for q in ('p','q','count'))+' '+p+' '+h
            proof(f'cell_{i}_{j}','exactCell '+arg,f'receipt {arg} archive{i} {flags} case_{i}'+refl*4)
    return '\n'.join(out)+'\n'

def all_names(rows):
    return [n for i in range(len(rows)) for n in [f'case_{i}']+[f'cell_{i}_{j}' for j in range(4)]]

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
    (d/'Detail.v').write_text('Require Tables.\n'+''.join('Print Assumptions Tables.'+k+'.\n' for k in names+['certify','receipt']))
    proof=run(d,'rocq','c','-q','Detail.v')
    require(proof.count('Closed under the global context')==len(names)+2 and 'Axioms:' not in proof,proof)
    run(d,'rocqchk','-silent','Tables')
    print('PASS Rocq receipt and dependency check',digest(d/'Tables.v'),flush=True)

if __name__=='__main__':
    import copy
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        rows=[trial(progs,s) for s in examples().values()]
        for item in rows:print(item['request'],'=>',item['status'],item['solo'],item['duo'],len(item['all_paths']))
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(rows[i])
            b.update(change)
            return b
        def cell(i,j,**change):
            r=tweak(i)
            r['cells'][j].update(change)
            return r
        controls=[
            ('suppress pair freedom',tweak(0,duo=False),'certify'),
            ('miss a four-line exception',tweak(5,solo=True),'certify'),
            ('invent a total',tweak(0,t=43),'certify'),
            ('drop one possibility',tweak(0,all_paths=rows[0]['all_paths'][1:]),'certify'),
            ('reverse the names',tweak(0,a=7,b=6),'certify'),
            ('change observed weight',cell(0,0,p=1),'receipt'),
            ('conceal exposed answers',cell(0,0,marks='00?????'),'receipt'),
            ('invent unrelated certainty',cell(0,1,marks='0100000'),'receipt'),
            ('change multiplicity',cell(0,1,count=2),'receipt'),
            ('erase the last line',cell(0,0,paths=['001111']),'receipt'),
            ('make a mixed pair unique',cell(0,1,paths=rows[0]['cells'][1]['paths'][:1]),'receipt')]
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
