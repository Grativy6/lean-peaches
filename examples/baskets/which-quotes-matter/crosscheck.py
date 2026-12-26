"""Translate the proposed mask into smallest-copy and challenge propositions."""
import re,shutil
from pathlib import Path
from tempfile import TemporaryDirectory
from check import build,call,ids,decode,validate,msg
from verify import ROOT,run,require,common,LEAN,ROCQ,digest,PINS,OLD,EXTRA

def parse(s):
    fields=s.split()
    def number(x,lo,hi):
        require(re.fullmatch('0|[1-9][0-9]?',x) and lo<=int(x)<=hi,'index or size')
        return int(x)
    require(2<=len(fields)<=66,'need size and requested copy')
    t=number(fields[0],0,17)
    groups=[]
    words=[]
    for token in fields[2:]:
        a,sep,b=token.partition(':')
        require(sep and ((not t and b=='-') or (t and len(b)==t and set(b)<=set('01'))),'invalid quote word')
        groups.append(number(a,1,64)-1)
        words.append(b)
    request=fields[1]
    proposed=None if request=='best' else ([] if request=='-' else
             [number(x,1,len(groups))-1 for x in request.split(',')])
    require(proposed is None or len(proposed)==len(set(proposed)),'repeated slot')
    matrix=[sum(1<<k for k,b in enumerate(word) if b=='1') for word in words]
    return t,matrix,groups,proposed

def trials(exes,inputs):
    left,right=(call(e,inputs) for e in exes)
    require(left==right,'Rust builds')
    rows=[]
    for case,report in zip(inputs,left,strict=True):
        t,values,groups,proposed=parse(case)
        validate(t,values,groups,report,proposed)
        rows.append((case,report))
    return rows

def samples():
    data=' 1:10 1:01 1:11 1:10'
    return ['2 best'+data,'2 1,2 1:10 1:01 1:11 2:10','2 2,4'+data,
            '2 3,4,2'+data,'2 2,3'+data,'2 -'+data,'0 best','0 1 1:- 1:-',
            '0 1 1:- 2:-','3 best 1:100 1:010 1:111 1:001 2:011 3:100',
            '2 best 1:10 2:01 3:11 4:10',msg(17,[1<<k for k in range(17)],[0]*17)]

def render(rows,lean):
    out=[(ROOT/'proof'/('Certificate.lean' if lean else 'Certificate.v')).read_text()]
    add=out.append
    def array(xs):return '['+(', ' if lean else ';').join(map(str,xs))+']'
    def view(label,vs):
        data=array(vs)
        add(f'def {label} (i : Nat) : Nat := {data}[i]?.getD 0' if lean else
            f'Definition {label} (i : nat) : nat := nth i {data} 0.')
    for k,(raw,answer) in enumerate(rows):
        t,values,groups,requested=parse(raw)
        best,links,kind,why=decode(answer)
        proposed=best if requested is None else requested
        m,r,p=len(groups),len(best),len(proposed)
        bits=array(array('true' if x>>l&1 else 'false' for l in range(t)) for x in values)
        d,g,f,y,s,x=[b+str(k) for b in ('quotes','groups','best','chosen','assign','choice')]
        add('')
        add(f'def {d} (i j : Nat) : Bool := ({bits}[i]?.getD [])[j]?.getD false' if lean else
            f'Definition {d} (i j : nat) : bool := nth j (nth i {bits} []) false.')
        view(g,groups);view(f,best);view(y,proposed);view(s,[best.index(j) for j in links])
        if kind!='gap':
            selection=[next(j for j,b in enumerate(proposed)
                        if groups[i]==groups[b] and values[b]&~values[i]==0) for i in range(m)]
            view(x,selection)
        def small(n,sel,via):
            if lean:
                return (f'(KeepQuotes.price_law {t} h {m} {d} {g} {n} {sel} hh).mpr '
                        f'⟨fits rfl,covers {via} rfl,tight rfl⟩')
            return (f'proj2 (KeepQuotes.price_law {t} h {m} {d} {g} {n} {sel} hh) '
                    f'(conj (fits {n} {m} {sel} eq_refl) (conj (covers {t} {m} {n} {d} {g} {sel} {via} eq_refl) '
                    f'(tight {t} {n} {d} {g} {sel} eq_refl)))')
        fixed=f'Smallest {t} h {m} {d} {g} {r} {f}'
        paid=f'Smallest {t} h {m} {d} {g} {p} {y}'
        safe=f'Sound {t} h {m} {d} {g} {p} {y}'
        if kind=='gap':
            i=why[0]-1
            sv=f'(Screen {t} {d} {g} {i})'
            test=f'(Probe {t} {d} {i})'
            more=(f'both (Fits {p} {m} {y}) (both (InScope {t} h {m} {d} {g} {sv}) '
                  f'(both (Has (addN {t} h) {m} {t+1} {sv} {test}) '
                  f'(deny (Has (addN {t} h) {p} {t+1} (Pull {y} {sv}) {test}))))')
        elif kind=='extra':more=f'both ({safe}) (deny ({paid}))'
        else:more=paid
        stmt=f'both ({fixed}) ({more})'
        if lean:
            add(f'theorem claim_{k} (h : Nat) (hh : 0<h) : {stmt} := by')
            add(f'  have best : {fixed} := '+small(r,f,s))
            add('  refine ⟨best,?_⟩')
            if kind=='smallest':add('  exact '+small(p,y,x))
            if kind=='extra':
                add(f'  refine ⟨(KeepQuotes.exact_law _ _ _ _ _ _ _ hh).mpr ⟨fits rfl,covers {x} rfl⟩,?_⟩')
                add(f'  intro b;exact (show ¬{p}≤{r} by decide) (b.2 {r} {f} best.1)')
            if kind=='gap':
                add(f'  refine ⟨fits rfl,screen_law _ _ _ _ _ _,?_⟩')
                add(f'  exact gap_law {t} h {m} {d} {g} {p} {y} {i} hh (show {i}<{m} by decide) (lost rfl)')
        else:
            add(f'Theorem claim_{k} (h : nat) (hh : 0<h) : {stmt}.')
            add(f'Proof. assert (best : {fixed}) by exact ('+small(r,f,s)+').')
            add('  split;[exact best|].')
            if kind=='smallest':add('  exact ('+small(p,y,x)+').')
            if kind=='extra':
                add(f'  split;[apply (proj2 (KeepQuotes.exact_law {t} h {m} {d} {g} {p} {y} hh))|].')
                add(f'  - exact (conj (fits {p} {m} {y} eq_refl) (covers {t} {m} {p} {d} {g} {y} {x} eq_refl)).')
                add(f'  - intros [_ b]. pose proof (b {r} {f} (proj1 best)) as size. unfold leN in size. lia.')
            if kind=='gap':
                add(f'  split;[exact (fits {p} {m} {y} eq_refl)|]. split;[apply screen_law|].')
                add(f'  apply (gap_law {t} h {m} {d} {g} {p} {y} {i} hh ltac:(unfold ltN;lia)).')
                add(f'  exact (lost {t} {p} {d} {g} {y} {i} eq_refl).')
            add('Qed.')
    return '\n'.join(out)+'\n'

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

def replay(d,files,rows):
    # Always compile freshly constructed proof terms, even during a comparison.
    for name in ('Review.lean','Review.v'):(d/name).write_bytes(files[name])
    run(d,'lean','-j2','-DwarningAsError=true','-o','Review.olean','Review.lean')
    names=['claim_'+str(i) for i in range(len(rows))]
    (d/'Detail.lean').write_text('import Review\n'+''.join('#print axioms '+k+'\n' for k in names))
    report=run(d,'lean','-j2','-DwarningAsError=true','Detail.lean').strip()
    lines=report.splitlines()
    require(len(lines)==len(names),'Lean claim count')
    for name,v in zip(names,lines):
        a=re.fullmatch("'"+name+r"' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",v)
        require(a and (not a[1] or set(a[1].split(', '))<={'propext','Quot.sound','Classical.choice'}),v)
    print(report)
    nd=d/'Receipt.ndjson'
    with nd.open('wb') as f:run(d,'leanexport','Review','--',*names,stream=f)
    h=digest(nd)
    require('Lean default kernel accepts' in run(d,'leanchecker','--from-export',str(nd)),'Lean replay')
    out=run(d,'lean4lean','-v','--import',str(nd))
    require(all(('adding thmDecl '+name) in out for name in names) and h==digest(nd),'lean4lean receipt')
    print('PASS Lean receipt in both readers',h,flush=True)
    run(d,'rocq','c','-q','Review.v')
    (d/'Detail.v').write_text('Require Review.\n'+''.join('Print Assumptions Review.'+k+'.\n' for k in names))
    proof=run(d,'rocq','c','-q','Detail.v')
    require(proof.count('Closed under the global context')==len(names) and 'Axioms:' not in proof,proof)
    run(d,'rocqchk','-silent','Review')
    print('PASS Rocq receipt and dependency check',digest(d/'Review.v'),flush=True)




def sources(rows):
    return {'Review.lean':render(rows,True).encode(),'Review.v':render(rows,False).encode()}

if __name__=='__main__':
    common()
    with TemporaryDirectory() as temp:
        d=Path(temp)
        rows=trials([build(d,k) for k in (0,3)],samples())
        for i,(q,v) in enumerate(rows):print('claim',i,q,'=>',v)
        files=sources(rows)
        for f,b in files.items():require((ROOT/'examples'/f).read_bytes()==b,'proof changed')
        prepare(d)
        replay(d,files,rows)
        print('PASS',len(rows),'smallest-copy and proposed-copy results for arbitrary positive hidden counts.')
        wrong=[
          ('false grouping',('2 1,2,4 1:10 1:01 1:11 2:10','1,2 1,2,1,1 extra')),
          ('duplicate retained',('2 best 1:10 1:01 1:11 1:10','1,2,4 1,2,1,4 smallest')),
          ('reversed representative',('2 best 1:10 1:01 1:11 1:10','1,2 2,1,1,1 smallest')),
          ('false missing record',('2 1,2 1:10 1:01 1:11 1:10','1,2 1,2,1,1 gap 4 2 1'))]
        for why,pair in wrong:
            for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                             (False,['rocq','c','-q','Wrong.v'])]:
                file=d/cmd[-1]
                file.write_text(render([pair],lean),encoding='utf8',newline='\n')
                result=run(d,*cmd,error=True)
                require(any(x in result.lower() for x in ('mismatch','expected','unable to unify','refl','has type')),result[:440])
                print('REJECT',why,file.name,digest(file))
