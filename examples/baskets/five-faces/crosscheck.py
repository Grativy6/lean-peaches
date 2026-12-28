"""Bind the ordered answers and both graph summaries to a fresh proof in each language."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil
from verify import ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ,common
from check import agree,build,controls,direct

def parse(line):
    require(type(line) is str and line.isascii() and line.startswith('audit '),'Use audit and eight binary rows.')
    rows=line[6:].split(',')
    require(len(rows)==8 and len(set(rows))==8 and all(re.fullmatch('[01]{7}',r) for r in rows),
        'Supply eight distinct rows with seven digits each.')
    return rows

def programs(d):return [build(d,o) for o in (0,3)]
def trial(progs,line):
    data=parse(line)
    message,=agree(progs,[line])
    require(message==direct(data),'Rust differs from direct enumeration')
    out=message.split()
    obj=dict(request=line,status=out[0],rows=sorted(data))
    if out[0]=='fits':
        _,cols,hole,sm,bits,edges,faces,old,new=out
        obj.update(mirrored=True,open=True,cols=list(map(int,cols.split(','))),
            hole=int(hole),small=sm,parity=bits,extraNum=int(bits[:4],2))
    else:
        _,mirror,free,edges,faces=out
        obj.update(mirrored=mirror=='1',open=free=='1')
    return dict(obj,edges=[] if edges=='-' else edges.split(','),
               faces=[] if faces=='-' else faces.split(','))

def examples():
    return {n:'audit '+','.join(r) for n,r in controls().items()}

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
        data=arr(r['rows'])
        out.append(f'def archive{i} : History := {data}' if lean else f'Definition archive{i} : History := {data}.')
        flags=' '.join(str(r[k]).lower() for k in ('mirrored','open'))
        witness=f"archive{i} {arr(r['edges'])} {arr(r['faces'])} {flags}"
        proof(f'case_{i}','tag '+witness,'certify '+witness+refl*4)
        if r['status']=='fits':
            raw=f"archive{i} {nums(r['cols'])} {r['hole']} {r['extraNum']} {nums(r['small'])} {nums(r['parity'])}"
            proof(f'parity_{i}','fixable '+raw,'receipt '+raw+refl*12)
    return '\n'.join(out)+'\n'

def all_names(rows):
    return [n for i,r in enumerate(rows) for n in [f'case_{i}']+([f'parity_{i}'] if r['status']=='fits' else [])]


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
        for item in rows:print(item['request'],'=>',item['status'],item['mirrored'],item['open'],len(item['faces']))
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(rows[i])
            b.update(change)
            return b
        controls=[
            ('omit one balanced edge',tweak(0,edges=rows[0]['edges'][1:]),'certify'),
            ('add the mixed triple 123',tweak(0,faces=rows[0]['faces']+['123']),'certify'),
            ('hide a triple',tweak(0,faces=rows[0]['faces'][:-1]),'certify'),
            ('mislabel the changed sheet',tweak(6,mirrored=True),'certify'),
            ('admit a repeated column',tweak(7,open=True),'certify'),
            ('assign a face to an old ordering',tweak(3,faces=rows[0]['faces']),'certify'),
            ('reverse the input records',tweak(0,rows=rows[0]['rows'][::-1]),'receipt'),
            ('move the hole',tweak(0,hole=2),'receipt'),
            ('flip a parity bit',tweak(0,parity='10010111'),'receipt'),
            ('wrong extra column',tweak(0,extraNum=14),'receipt'),
            ('repeat a query',tweak(0,small='335'),'receipt'),
            ('flip seven in the reader',tweak(0,cols=[15]+rows[0]['cols'][1:]),'receipt')]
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
