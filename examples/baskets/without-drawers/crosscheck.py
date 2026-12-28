"""Compile actual submitted frequency receipts in both proof systems."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil
from verify import ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ,common
from check import agree,build,read,observed,csv

def preflight(u):
    # Predict the formal reader's work even on junk inputs. It discards
    # one occurrence if present, so a bad quotient can consume no entries.
    if not u:return
    scale=min(u)+max(u)
    remaining=list(u)
    volume=1
    for _ in u:
        if not remaining:break
        a=scale//min(remaining)
        if not 2<=a<=len(remaining):break
        volume*=a
        require(volume<=256,'Outside the small proof budget for apparent scale')
        for i in range(1,a):
            x=i*(scale//a)
            for y in (x,scale-x):
                if y in remaining:remaining.remove(y)

def vector(s):
    if s=='-':return ()
    require(re.fullmatch(r'[1-9][0-9]{0,2}(?:,[1-9][0-9]{0,2})*',s),'Positive unpadded integers')
    v=tuple(map(int,s.split(',')))
    require(max(v)<=128,'Proof mode allows appearances from 1 through 128')
    return v

def parse(line):
    require(type(line) is str and line.isascii() and len(line)<=256,'Short ASCII request')
    f=line.split(' ')
    require(len(f)==3 and f[0]=='read','Use read first second')
    u,v=vector(f[1]),vector(f[2])
    require(len(u)+len(v)<=22,'Proof mode allows up to 22 entries in total')
    preflight(u)
    return u,v

def programs(d):return [build(d,o) for o in (0,3)]

def trial(progs,line):
    u,v=parse(line)
    out=agree(progs,[line])[0]
    r={'request':line,'first':list(u),'second':list(v),'status':'rejected'}
    if out.startswith('refuse '):
        require(out[7:] in ['multiplicity','ratio','width','parity','scale','roundtrip'],'unexpected refusal')
        return dict(r,detail=out[7:])
    require(re.fullmatch(r'manual [1-9]\d{0,2} [1-9]\d? [1-9]\d? [\d,]{1,88}',out),'bad reply')
    _,m,n,k,shape=out.split()
    t=vector(shape)
    require(min(t)>=2 and max(t)<=43 and sum(t)==int(n) and list(t)==sorted(t) and
            int(n)//2==int(k) and sum(x%2 for x in t)>=3 and int(n)%2==1,'shape')
    num,bags=observed(t)
    require((int(m), tuple(sorted(u)),tuple(sorted(v)))==(num,*bags),'direct layer count')
    return dict(r,status='accepted',shape=list(t),m=num,n=int(n),k=int(k),
                even=[x//2+1 for x in t if not x%2],odd=[x//2+1 for x in t if x%2])

def examples():
    def packet(*t):return read(*observed(t)[1])
    return {
        'first':packet(2,3,3,3),'scaled':read([2,2],[8]*6),
        'west':packet(3,3,7),'east':packet(3,5,5),
        'north':packet(2,2,2,3,3,3,10),'south':packet(3,3,3,4,6,6),
        'tie-a':packet(3,9,9),'tie-b':packet(5,5,11),
        'mixed':read([6,4,2,4,4,2,4,6],[16,24,32,24,24,16,32,24]),
        'seventeen':packet(2,3,3,3,6),
        'two-extra':read([6,4,2,4,4,2,4,6],[16,24,16,32,24,24,16,32,24,16]),
        'missing':read([], [2]*5),'crowd':read([], [2]*8),
        'split':read([2,3],[10]*6),'unpaid':read([1,1,1,2],[6]*6),
        'long':read([], [17,17]),'blank':read([],[])
    }

def render(rows,lean):
    out=[(ROOT/'proof'/('Reader.lean' if lean else 'Reader.v')).read_text().rstrip()]
    sep=', ' if lean else ';'
    blank=' rfl' if lean else ' eq_refl'
    for i,r in enumerate(rows):
        def data(key):
            k=key+str(i)
            values='['+sep.join(map(str,r[key]))+']'
            out.append(f'def {k} : Row := {values}' if lean else f'Definition {k} : Row := {values}.')
            return k
        args=data('first')+' '+data('second')
        if r['status']=='accepted':
            args+=' '+' '.join(data(x) for x in ['shape','even','odd'])+' '+' '.join(str(r[x]) for x in ('m','n','k'))
            stmt='promises '+args
            command='showYes '+args+blank*5
        else:
            stmt=('¬ ' if lean else '~ ')+'Possible '+args
            command='showNo '+args+blank
        if lean:out.append(f'theorem case_{i} : {stmt} := by\n  exact {command}')
        else:out.append(f'Theorem case_{i} : {stmt}.\nProof. exact ({command}). Qed.')
    return '\n'.join(out)+'\n'

def all_names(rows):
    return [f'case_{i}' for i in range(len(rows))]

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
    (d/'Detail.v').write_text('Require Tables.\n'+''.join('Print Assumptions Tables.'+k+'.\n' for k in names+['showYes','showNo']))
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
        for item in rows:print(item['request'],'=>',item['status'],item.get('shape',item.get('detail')))
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(rows[i])
            b.update(change)
            return b
        controls=[
            ('another manual',tweak(0,shape=[2,3,3,5]),'showYes'),
            ('inflate M',tweak(0,m=4),'showYes'),
            ('change allowance',tweak(0,k=6),'showYes'),
            ('add a drawer',tweak(0,n=12),'showYes'),
            ('wrong factor',tweak(0,even=[3]),'showYes'),
            ('reuse another branch',tweak(2,second=rows[3]['second']),'showYes'),
            ('erase an entry',tweak(0,first=[1]),'showYes'),
            ('approve scaled input',tweak(0,first=[2,2],second=[8]*6),'showYes'),
            ('reject valid packet',tweak(0,status='rejected'),'showNo')]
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
