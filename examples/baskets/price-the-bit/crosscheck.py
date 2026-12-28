"""Issue brackets for one two-height request in Lean and Rocq."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil
from verify import ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ,common
from check import agree,build,oracle

def parse(line):
    require(type(line) is str and line.isascii() and len(line)<=20,'Short ASCII request')
    f=line.split(' ')
    require(len(f)==3 and f[0]=='read','Use read H J')
    require(all(re.fullmatch(r'0|[1-9][0-9]{0,3}',x) and int(x)<=2500 for x in f[1:]),
            'The small proof reader accepts unpadded heights 0 through 2500.')
    return int(f[1]),int(f[2])

def programs(d):return [build(d,o) for o in (0,3)]
def trial(progs,line):
    h,j=parse(line)
    a=agree(progs,[line])[0]
    require(a==oracle(h,j),'integer roots differ')
    state,gap,c,d,x,y=a.split()
    q={'request':line,'status':state,'h':h,'j':j,'gap':int(gap),'c':int(c),'d':int(d),
       'x':int(x),'y':int(y),'sx':bool(int(x)),'ty':bool(int(y))}
    if state=='ask':
        got=agree(progs,[f'answer {h} {j} yes',f'answer {h} {j} no'])
        require(got==['scale '+y,'scale '+x],'wrong route')
        q['yes']=int(y)
        q['no']=int(x)
    return q

def examples():
    return {'river':'read 288 280','copper':'read 72 70','next':'read 2450 2448',
            'odd':'read 36 35','square':'read 81 72','triangle':'read 60 54',
            'one-height':'read 16 0','odd-only':'read 17 0','wrong':'read 73 70',
            'nondisjoint':'read 8 8','backwards':'read 8 9','zero':'read 0 0',
            'small':'read 6 4','upper':'read 2500 2499','upper-triangle':'read 2500 2498'}

def render(rows,lean):
    out=[(ROOT/'proof'/('Reader.lean' if lean else 'Reader.v')).read_text().rstrip()]
    refl=' rfl' if lean else ' eq_refl'
    for i,r in enumerate(rows):
        args=' '.join(str(r[k]).lower() for k in ('h','j','gap','c','d','x','y','sx','ty'))
        stmt='ticket '+args
        command='certify '+args+refl*6
        if lean:out.append(f'theorem case_{i} : {stmt} := by\n  exact {command}')
        else:out.append(f'Theorem case_{i} : {stmt}.\nProof. exact ({command}). Qed.')
    return '\n'.join(out)+'\n'

def all_names(rows):return [f'case_{i}' for i in range(len(rows))]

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
    (d/'Detail.v').write_text('Require Tables.\n'+''.join('Print Assumptions Tables.'+k+'.\n' for k in names+['check_bands','certify']))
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
        for item in rows:print(item['request'],'=>',item['status'],item['x'],item['y'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(rows[i])
            b.update(change)
            return b
        controls=[
          ('turn off the full-gap reading',tweak(0,sx=False,x=0),'certify'),
          ('turn off the half-gap reading',tweak(0,ty=False,y=0),'certify'),
          ('increase reported gap',tweak(0,gap=9),'certify'),
          ('reverse the two answers',tweak(0,x=4,y=8),'certify'),
          ('override the upper square bound',tweak(0,c=5),'certify'),
          ('override the lower triangular bound',tweak(0,d=9),'certify'),
          ('approve a rounded half',tweak(3,ty=True,y=1),'certify'),
          ('claim no answer from a single height',tweak(6,ty=False,y=0),'certify'),
          ('fake a single result',tweak(8,x=3,sx=True),'certify'),
          ('give an unordered pair a positive scale',tweak(10,y=1,ty=True),'certify')]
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
