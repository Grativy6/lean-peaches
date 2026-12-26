"""Generate proof sources for observable matches and irreducible conflicts."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import build,call,parse,investigate,encode
from verify import common,ROOT,run,require,digest,PINS,OLD,LEAN,ROCQ

def samples():
    return ['4 1000 0100 0010','4 1000 0000 0010','3 110 101','3 110 101 011',
            '4 1100 0010 0001','0','0 -','3','2 00 00','2 11 11',encode(17,[1<<i for i in range(17)])]

def render(rows,lean):
    out=['import LineItems','open RunNames LineItems'] if lean else [
        'From Stdlib Require Import List Arith Lia.', 'Import ListNotations.', 'Require Import RunNames LineItems.']
    add=out.append
    def array(xs):return '['+(', ' if lean else ';').join(map(str,xs))+']'
    def name(fn,body):
        add((f'def {fn} (a : Nat) : Nat := {array(body)}[a]?.getD 0' if lean else
             f'Definition {fn} (a : nat) : nat := nth a {array(body)} 0.'))
    def loop(count,pad='  '):
        if not count:return
        if lean:
            add(pad+f'iterate {count}')
            add(pad+'  cases b')
            add(pad+'  case zero => rfl')
            add(pad+'  rename_i b')
        else:add(pad+f'do {count} (destruct b as [|b];[reflexivity|]).')
    for i,(msg,result) in enumerate(rows):
        t,words=parse(msg)
        n=len(words)
        ds,view,row,first=[s+str(i) for s in ('diff','view','reply','slot')]
        bits=array(array('true' if x=='1' else 'false' for x in s if x!='-') for s in words)
        add('')
        if lean:add(f'def {ds} (i b : Nat) : Bool := ({bits}[i]?.getD [])[b]?.getD false')
        else:add(f'Definition {ds} (i b : nat) : bool := nth b (nth i {bits} []) false.')
        status,*values=result.split()
        if status=='match':
            w=int(values[0])-1
            goal=f'Whole {t} {n} {ds}'
            if lean:
                add(f'theorem claim_{i} : {goal} := by')
                add(f'  refine ⟨{w},by unfold ltN;decide,?_⟩')
                add(f'  intro b h; change b<{t} at h')
                loop(t)
                add('  omega')
            else:
                add(f'Theorem claim_{i} : {goal}.')
                add(f'Proof. exists {w}. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.')
                loop(t)
                add('  lia. Qed.')
            continue
        k,mask,_,*idx=map(int,values)
        chosen=[q for q in range(t) if mask>>q&1]
        require(len(chosen)==len(idx)==k and mask<1<<t,'price and witness lengths')
        covering=[next((a for a,x in enumerate(chosen) if r[x]=='1'),0) for r in words]
        name(view,chosen);name(row,[x-1 for x in idx]);name(first,covering)
        exp=f'Exposes {t} {n} {k} {ds} {view}'
        conclusion=(f'both (deny (Whole {t} {n} {ds})) (both ({exp})\n'
                    f'    (allN (fun a => implies (ltN a {k})\n'
                    f'      (both (ltN ({view} a) {t}) (both (ltN ({row} a) {n})\n'
                    f'        (allN (fun b => implies (ltN b {k})\n'
                    f'          (eqB ({ds} ({row} a) ({view} b)) (sameN a b)))))))))')
        require(conclusion.count('(')==conclusion.count(')'),conclusion)
        if lean:
            add(f'theorem claim_{i} : {conclusion} := by')
            add(f'  have fail : {exp} := by')
            add(f'    intro x hx; change x<{n} at hx')
            if n:
                add(f'    refine ⟨{first} x,?_⟩')
                add(f'    iterate {n}')
                add('      cases x')
                add('      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl⟩')
                add('      rename_i x')
            add('    omega')
            add('  refine ⟨?_,fail,?_⟩')
            add('  · rintro ⟨i,hi,matchAll⟩')
            add('    obtain ⟨a,_,ha,e⟩ := fail _ hi')
            add('    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))')
            add(f'  · intro a ha; change a<{k} at ha')
            if k:
                add(f'    iterate {k}')
                add('      cases a')
                add('      case zero =>')
                add('        refine ⟨by unfold ltN;decide,by unfold ltN;decide,?_⟩')
                add(f'        intro b hb; change b<{k} at hb')
                loop(k,'        ')
                add('        omega')
                add('      rename_i a')
            add('    omega')
        else:
            add(f'Theorem claim_{i} : {conclusion}.')
            add(f'Proof. assert (fail : {exp}).')
            add('  { intros x hx. unfold ltN in hx.')
            if n:
                add(f'    exists ({first} x).')
                add(f'    do {n} (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).')
            add('    lia. }')
            add('  split.')
            add('  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].')
            add('    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.')
            add('  - split;[exact fail|]. intros a ha. unfold ltN in ha.')
            if k:
                add(f'    do {k} (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];')
                add(f'      intros b hb; unfold ltN in hb;do {k} (destruct b as [|b];[reflexivity|]);lia|]).')
            add('    lia. Qed.')
    return '\n'.join(out)+'\n'

def prepare(d):
    shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
    require('4.37.0-rc1' in run(d,'lean','--version'),'Lean version')
    for name in [*PINS,LEAN.stem]:
        p=LEAN if name==LEAN.stem else ROOT/'lean/pinned'/(name+'.lean')
        if name in PINS:require(digest(p)==PINS[name],name)
        shutil.copyfile(p,d/p.name)
        run(d,'lean','-j2','-DwarningAsError=true','-o',name+'.olean',p.name)
    for p in (OLD,ROCQ):
        shutil.copyfile(p,d/p.name)
        run(d,'rocq','c','-q',p.name)

def replay(d,files,rows):
    # Always compile freshly constructed proof terms, even during a comparison.
    for name in ('Invoice.lean','Invoice.v'):(d/name).write_bytes(files[name])
    run(d,'lean','-j2','-DwarningAsError=true','-o','Invoice.olean','Invoice.lean')
    names=['claim_'+str(i) for i in range(len(rows))]
    (d/'Detail.lean').write_text('import Invoice\n'+''.join('#print axioms '+k+'\n' for k in names))
    report=run(d,'lean','-j2','-DwarningAsError=true','Detail.lean').strip()
    lines=report.splitlines()
    require(len(lines)==len(names),'Lean claim count')
    for name,v in zip(names,lines):
        a=re.fullmatch("'"+name+r"' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",v)
        require(a and (not a[1] or set(a[1].split(', '))<={'propext','Quot.sound','Classical.choice'}),v)
    print(report)
    nd=d/'Receipt.ndjson'
    with nd.open('wb') as f:run(d,'leanexport','Invoice','--',*names,stream=f)
    h=digest(nd)
    require('Lean default kernel accepts' in run(d,'leanchecker','--from-export',str(nd)),'Lean replay')
    out=run(d,'lean4lean','-v','--import',str(nd))
    require(all(('adding thmDecl '+name) in out for name in names) and h==digest(nd),'lean4lean receipt')
    print('PASS Lean receipt in both readers',h,flush=True)
    run(d,'rocq','c','-q','Invoice.v')
    (d/'Detail.v').write_text('Require Invoice.\n'+''.join('Print Assumptions Invoice.'+k+'.\n' for k in names))
    proof=run(d,'rocq','c','-q','Detail.v')
    require(proof.count('Closed under the global context')==len(names) and 'Axioms:' not in proof,proof)
    run(d,'rocqchk','-silent','Invoice')
    print('PASS Rocq receipt and dependency check',digest(d/'Invoice.v'),flush=True)



def trials(exes,inputs):
    expected=[investigate(*parse(x)) for x in inputs]
    for exe in exes:require(call(exe,inputs)==expected,'Rust and the size-ordered reader disagree')
    return list(zip(inputs,expected,strict=True))

def sources(rows):
    return {'Invoice.lean':render(rows,True).encode(),'Invoice.v':render(rows,False).encode()}

if __name__=='__main__':
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        rows=trials([build(d,b) for b in (0,3)],samples())
        for k,(record,answer) in enumerate(rows):print('claim',k,record,'=>',answer)
        files=sources(rows)
        for f,b in files.items():require((ROOT/'examples'/f).read_bytes()==b,'illustrated file drift')
        prepare(d)
        replay(d,files,rows)
        print('PASS',len(rows),'cases from both Rust builds against size-ordered enumeration.')
        # This is an intentionally longer witness that is still irreducible.
        # Its two proofs must succeed and the shortest calculation must contradict it.
        longer=[('3 110 101','conflict 2 6 1 1 2')]
        require(rows[2][1]=='conflict 1 1 1 1','incorrect shortest control')
        replay(d,sources(longer),longer)
        print('PASS two-line irreducible conflict alongside a shorter one-line conflict.')
        for reason,case0 in [('wrong deletion quote',('3 100 010 001','conflict 3 7 1 2 1 3')),
                             ('uncovered quote',('3 110 101','conflict 1 2 1 1')),
                             ('invented complete match',('3 100','match 1'))]:
            for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                             (False,['rocq','c','-q','Wrong.v'])]:
                file=d/cmd[-1]
                file.write_text(render([case0],lean),encoding='utf8',newline='\n')
                msg=run(d,*cmd,error=True)
                require(any(k in msg.lower() for k in ('rfl','unify','mismatch','refl','reflexivity')),msg[:640])
                print('REJECT',reason,file.name,digest(file))
