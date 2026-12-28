"""Bind all invoice wire messages to direct nearest-order claims in two provers."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil
from verify import ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ,common
from check import agree,build,words,MODES,direct

def parse(line):
    require(type(line) is str and line.isascii() and len(line)<=22,'Short ASCII request')
    parts=line.split(' ')
    require(len(parts)==3 and parts[0]=='read' and parts[1] in MODES,'Use read and a mode')
    m,z=parts[1:]
    require(re.fullmatch('[01]{8}' if m=='before' else '[01]{7}',z),
            'Use seven bits plus one last bit for before mode only.')
    return m,z

def programs(d):return [build(d,o) for o in (0,3)]

def many(progs,lines):
    data=[parse(line) for line in lines]
    result=[]
    for line,(m,x),output in zip(lines,data,agree(progs,lines),strict=True):
        require(output==direct(m,x),'Rust differs from direct count')
        decision,used,wire,assessed=output.split()
        result.append(dict(request=line,mode=m,raw=x,used=used,wire=list(map(int,wire)),
                           distances=list(map(int,assessed)),verdict=int(decision)))
    return result

def trial(progs,line):return many(progs,[line])[0]

def examples():
    return {'bare':'read plain 0110110','checked':'read before 01101100',
            'alternate':'read before 01101101','late':'read after 0110110',
            'clean':'read before 00111100','missed':'read after 0111110'}

def universe():
    return ['read '+m+' '+s for m in MODES for s in words(8 if m=='before' else 7)]

def render(rows,lean):
    out=[(ROOT/'proof'/('Reader.lean' if lean else 'Reader.v')).read_text().rstrip()]
    sep=', ' if lean else ';'
    refl=' rfl' if lean else ' eq_refl'
    def nums(xs):return '['+sep.join(map(str,xs))+']'
    def bits(s):return nums('true' if x=='1' else 'false' for x in s)
    for i,r in enumerate(rows):
        mode=MODES.index(r['mode'])
        w=f"{mode} {bits(r['raw'])} {bits(r['used'])} {nums(r['wire'])} {nums(r['distances'])} {r['verdict']}"
        if lean:
            out.append(f'theorem case_{i} : valid {w} := by\n  exact certify {w}'+refl*7)
        else:
            out.append(f'Theorem case_{i} : valid {w}.\nProof. exact (certify {w}'+refl*7+'). Qed.')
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
        require(len(rows)==len({item['request'] for item in rows})==512,'coverage')
        demo=many(progs,list(examples().values()))
        for item in demo:print(item['request'],'=>',item['used'],item['verdict'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(demo[i])
            b.update(change)
            return b
        controls=[
            ('pretend A was recognized',tweak(0,verdict=1),'certify'),
            ('silently accept a double',tweak(1,verdict=4),'certify'),
            ('suppress the true single',tweak(2,verdict=0),'certify'),
            ('call a recomputation a delivery',tweak(3,mode='before'),'certify'),
            ('rewrite a source bit',tweak(3,raw='0110100'),'certify'),
            ('swap one parity',tweak(3,used='01101100'),'certify'),
            ('conceal the physical distances',tweak(3,wire=demo[3]['distances']),'certify'),
            ('overwrite the measured distances',tweak(3,distances=demo[3]['wire']),'certify'),
            ('leave out an order',tweak(0,wire=demo[0]['wire'][:-1]),'certify'),
            ('add a hidden bit',tweak(0,used='01101101'),'certify')]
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
