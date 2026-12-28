"""Check the output of the compiled clerk against the PEAR statements."""
from pathlib import Path
from tempfile import TemporaryDirectory
from math import gcd
from collections import Counter
import re,shutil
from verify import ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ,common
from check import agree,build,packet,observed,csv

def parse(line):
    require(type(line) is str and line.isascii() and len(line)<=256,'Short ASCII request')
    f=line.split(' ')
    require(len(f)==3 and f[0]=='quote','Use quote stock B')
    require(re.fullmatch(r'0|[1-9][0-9]{0,2}',f[1]) and int(f[1])<=512,'Stock from 0 through 512')
    if f[2]=='-':return int(f[1]),()
    require(re.fullmatch(r'[1-9][0-9]{0,2}(?:,[1-9][0-9]{0,2})*',f[2]),'Positive unpadded counts')
    v=tuple(map(int,f[2].split(',')))
    require(len(v)<=30 and max(v)<=320,'Proof reader accepts at most 30 slips marked up to 320')
    return int(f[1]),v

def programs(d):return [build(d,o) for o in (0,3)]

def trial(progs,line):
    stock,v=parse(line)
    out=agree(progs,[line])[0]
    r={'request':line,'stock':stock,'mail':list(v),'status':'rejected'}
    if out.startswith('refuse '):
        require(out[7:] in ['empty','half','readings','copies','width','number','ratio'],'unexpected refusal')
        return dict(r,detail=out[7:])
    require(re.fullmatch(r'fit(?: [0-9]{1,4}){7} (?:short|enough) [\d,]{1,128}',out),'bad reply')
    f=out.split()
    h,j,top,second,g,m,cap=map(int,f[1:8])
    odd=tuple(map(int,f[-1].split(',')))
    require(0<m<=320 and len(odd)>=3 and len(odd)%2==1 and tuple(sorted(odd))==odd and
            all(3<=x<=59 and x%2==1 for x in odd) and sum(x//2+1 for x in odd)==len(v),'bad lengths')
    size,(_,b)=observed(odd)
    require(size==1 and tuple(x*m for x in b)==tuple(sorted(v)),'direct recurrence disagrees')
    h0,j0=sorted(set((0,)+v),reverse=True)[:2]
    require((h,j,top,second,g)==(h0,j0,v.count(h0),v.count(j0),gcd(*v)),'counts')
    require(cap==sum(odd)+2*(m-1) and (f[-2]=='enough')==(stock>=cap),'stock')
    return dict(r,status='accepted',h=h,j=j,top=top,second=second,g=g,m=m,cap=cap,
        ready=f[-2]=='enough',factors=[x//2+1 for x in odd],odd=list(odd))

def examples():
    def sample(t,stock):
        m,(_,v)=observed(t)
        return packet(stock,v)
    return {
        'seventeen':packet(17,[16]*6),'enough':packet(23,[16]*6),
        'copper':sample((2,3,3,3,21,21),53),'olive':sample((11,11,31),53),
        'river':sample((2,2,2,3,21,21),51),'hill':sample((6,7,7,31),51),
        'overlap':sample((3,5,7),14),'empty-bin':sample((3,3,5,7,9),30),
        'triple':sample((5,5,5),16),'flat':sample((3,3,3),8),
        'twice':packet(17,[32]*6),'shorter':packet(17,[8]*6),
        'shuffled':packet(18,[4,2,6,3,4,2,3,6,4]),
        'altered':packet(17,[16]*5+[15]),'missing':packet(17,[16]*5),
        'odd-half':packet(17,[17]*6),'overfull':packet(17,[16]*8),
        'blank':packet(0,[]),'wrong-peak':packet(17,[1,2,3,4,5,6])}

def render(rows,lean):
    out=[(ROOT/'proof'/('Reader.lean' if lean else 'Reader.v')).read_text().rstrip()]
    sep=', ' if lean else ';'
    refl=' rfl' if lean else ' eq_refl'
    for i,r in enumerate(rows):
        def data(key):
            k=key+str(i)
            values='['+sep.join(map(str,r[key]))+']'
            out.append(f'def {k} : Row := {values}' if lean else f'Definition {k} : Row := {values}.')
            return k
        args=data('mail')
        if r['status']=='accepted':
            args+=' '+data('factors')+' '+data('odd')+' '+' '.join(str(r[x]) for x in ('m','stock','h','j','top','second','g','cap'))+' '+str(r['ready']).lower()
            stmt='ticket '+args
            command='showYes '+args+refl*13
        else:
            stmt=('¬ ' if lean else '~ ')+'Works '+args
            command='showNo '+args+refl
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
        for item in rows:print(item['request'],'=>',item['status'],item.get('cap',item.get('detail')))
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        def tweak(i,**change):
            b=copy.deepcopy(rows[i])
            b.update(change)
            return b
        controls=[
            ('double the scale',tweak(0,m=16),'showYes'),
            ('misreport the top',tweak(0,h=15),'showYes'),
            ('invent a lower bin',tweak(0,j=1),'showYes'),
            ('change the top multiplicity',tweak(0,top=2),'showYes'),
            ('change the next multiplicity',tweak(6,second=2),'showYes'),
            ('wrong gcd',tweak(0,g=8),'showYes'),
            ('wrong chain length',tweak(0,odd=[3,3,5]),'showYes'),
            ('shorten the cap by one',tweak(0,cap=22),'showYes'),
            ('promise enough at 17',tweak(0,ready=True),'showYes'),
            ('omit a repeated count',tweak(0,mail=[16]*5),'showYes'),
            ('reject possible mail',tweak(0,status='rejected'),'showNo')]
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
