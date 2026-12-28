"""Bind each recovered candidate set, line panel, reply pattern and fixed label to the precise arrival."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil
from verify import ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ,common
from check import agree,build,words,IDS,direct
STATES=['outside','clean','repair','single','ask']

def parse(line):
    require(type(line) is str and re.fullmatch('read [01]{8}',line),'Use read and eight bits.')
    return line[5:]

def programs(d):return [build(d,o) for o in (0,3)]

def many(progs,lines):
    data=[parse(line) for line in lines]
    result=[]
    for line,x,output in zip(lines,data,agree(progs,lines),strict=True):
        require(output==direct(x),'Disagreement with direct enumeration')
        flag,names,q,raw,labels=output.split()
        p=[] if names=='-' else list(names)
        result.append(dict(request=line,wire=x,status=flag,origins=p,
            lines=[] if q=='-' else list(map(int,q)),
            answers=[] if not p else [([] if s=='-' else list(map(int,s))) for s in raw.split(',')],
            labels=[] if labels=='-' else list(map(int,labels))))
    return result

def trial(progs,line):return many(progs,[line])[0]

def examples():
    return {'three':'read 01101100','double':'read 00000110','one':'read 00000011',
            'clean':'read 00111100','repaired':'read 01101101','outside':'read 00000000'}

def universe():return ['read '+s for s in words(8)]

def render(rows,lean):
    out=[(ROOT/'proof'/('Reader.lean' if lean else 'Reader.v')).read_text().rstrip()]
    sep=', ' if lean else ';'
    refl=' rfl' if lean else ' eq_refl'
    def nums(xs):return '['+sep.join(map(str,xs))+']'
    def bits(s):return nums('true' if x=='1' else 'false' for x in s)
    for i,r in enumerate(rows):
        names=nums(IDS.index(k) for k in r['origins'])
        replies=nums(nums(a) for a in r['answers'])
        w=f"{bits(r['wire'])} {STATES.index(r['status'])} {names} {nums(r['lines'])} {replies} {nums(r['labels'])}"
        if lean:
            out.append(f'theorem case_{i} : claim {w} := by\n  exact certify {w}'+refl*8)
        else:
            out.append(f'Theorem case_{i} : claim {w}.\nProof. exact (certify {w}'+refl*8+'). Qed.')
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
        require(len(rows)==len({item['request'] for item in rows})==256,'coverage')
        demo=many(progs,list(examples().values()))
        for item in demo:print(item['request'],'=>',item['status'],item['origins'],item['lines'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(demo[i])
            b.update(change)
            return b
        controls=[
            ('omit D because K is trusted',tweak(0,origins=['A','C']),'certify'),
            ('report clean receipt',tweak(0,status='clean'),'certify'),
            ('reverse a reply',tweak(0,answers=[[1,0],[1,1],[0,0]]),'certify'),
            ('give one summary twice',tweak(0,labels=[2,1,1]),'certify'),
            ('ask the same line twice',tweak(0,lines=[1,1]),'certify'),
            ('replace a question with K',tweak(1,lines=[8]),'certify'),
            ('ask for an unnecessary answer',tweak(2,lines=[4]),'certify'),
            ('swap arrival',tweak(3,wire='01101100'),'certify'),
            ('hide a repair',tweak(4,status='clean'),'certify'),
            ('invent a sender',tweak(5,origins=['E']),'certify')]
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
