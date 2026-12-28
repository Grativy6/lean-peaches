"""Formally bind the range and one possible history to a submitted cap and bill."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil
from math import isqrt
from verify import ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ,common
from check import agree,build,exact,measure,pay,witness,words,weights

def parse(line):
    require(type(line) is str and line.isascii() and len(line)<=24,'Short ASCII request')
    a=line.split(' ')
    require(len(a)==3 and a[0]=='bill' and
            all(re.fullmatch(r'0|[1-9][0-9]{0,3}',s) for s in a[1:]),'Use bill cap total')
    b,x=map(int,a[1:])
    require(b<=2500 and x<=1300,'Proof mode accepts caps 0..2500 and totals 0..1300')
    return b,x

def programs(d):return [build(d,o) for o in (0,3)]
def trial(progs,line):
    b,x=parse(line)
    record,out,ways=agree(progs,[f'invoice {b}',f'witness {b} {x}',f'ways {b} {x}'])
    require(record==exact(b),'different price')
    count,w,c,d,bands=measure(b)
    p=witness(b,x,out)
    ws=weights(b)
    num=pay(ws)[x]
    require(ways==f'ways {num}' and (p is None)==(num==0),'ways')
    enabled=p is not None
    result=dict(request=line,b=b,k=len(bands),x=x,n=count,w=w,hi=2*w,bits=w.bit_length(),
        c=c,d=d,rows=[list(e) for e in bands],cut=isqrt(b//2)+1,ok=enabled,
        status='possible' if enabled else 'impossible',computed_ways=num)
    if enabled:
        path=words(b,p)
        require(agree(progs,[f'charge {b} {path}'])==[f'total {x}'],'recomputed sum')
        result['path']=path
    return result

def examples():
    return {'middle':'bill 512 42','low':'bill 512 28','high':'bill 512 56',
            'wrong':'bill 512 57','zero':'bill 0 0','before':'bill 71 1',
            'single':'bill 72 2','two':'bill 144 4','four':'bill 288 17',
            'seventeen':'bill 1225 169','last':'bill 2449 600','second':'bill 2450 600',
            'limit':'bill 2500 1192','lost':'bill 2450 595'}

def render(rows,lean):
    out=[(ROOT/'proof'/('Reader.lean' if lean else 'Reader.v')).read_text().rstrip()]
    sep=', ' if lean else ';'
    refl=' rfl' if lean else ' eq_refl'
    def nums(a):return '['+sep.join(map(str,a))+']'
    def proof(name,stmt,command):
        out.append(f'theorem {name} : {stmt} := by\n  exact {command}' if lean else
                   f'Theorem {name} : {stmt}.\nProof. exact ({command}). Qed.')
    for i,r in enumerate(rows):
        rowsArg='['+sep.join(nums(q) for q in r['rows'])+']'
        args=' '.join(str(r[k]) for k in ('b','k','x','n','w','hi','bits','c','d'))+' '+rowsArg+' '+str(r['ok']).lower()
        proof(f'case_{i}','ticket '+args,'certify '+args+' '+str(r['cut'])+refl*10)
        if r['ok']:
            p=nums([] if r['path']=='-' else list(r['path']))
            head=f"{r['b']} {r['k']} {r['x']}"
            proof(f'possible_{i}','inRoll '+p+' (Ways '+head+')','receipt '+head+' '+p+refl*3)
    return '\n'.join(out)+'\n'

def all_names(rows):
    return [f'case_{i}' for i in range(len(rows))]+[f'possible_{i}' for i,r in enumerate(rows) if r['ok']]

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
    (d/'Detail.v').write_text('Require Tables.\n'+''.join('Print Assumptions Tables.'+k+'.\n' for k in names+['minimal','certify','receipt']))
    proof=run(d,'rocq','c','-q','Detail.v')
    require(proof.count('Closed under the global context')==len(names)+3 and 'Axioms:' not in proof,proof)
    run(d,'rocqchk','-silent','Tables')
    print('PASS Rocq receipt and dependency check',digest(d/'Tables.v'),flush=True)

if __name__=='__main__':
    import copy
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        rows=[trial(progs,s) for s in examples().values()]
        for item in rows:print(item['request'],'=>',item['status'],item['n'],item['computed_ways'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(rows[i])
            b.update(change)
            return b
        controls=[
          ('omit the last group',tweak(0,k=0),'certify'),
          ('alter the next root',tweak(0,c=34),'certify'),
          ('drop one callback',tweak(0,n=6),'certify'),
          ('drop a weight inside the group',tweak(0,rows=[[6,8,6]]),'certify'),
          ('raise the lowest possible price',tweak(0,w=29),'certify'),
          ('change the ceiling',tweak(0,hi=55),'certify'),
          ('deny a valid payment',tweak(0,ok=False),'certify'),
          ('claim a four-bit label',tweak(0,bits=4),'certify'),
          ('overstate the minimum width',tweak(0,bits=6),'certify'),
          ('flip the first answer',tweak(0,path='0100001'),'receipt'),
          ('approve an impossible invoice',tweak(3,ok=True,path='1111111'),'certify')]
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
