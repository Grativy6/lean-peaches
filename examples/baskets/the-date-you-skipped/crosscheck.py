"""Recheck the actual slots selected by Rust against finite admitted menus."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import build,call,case,check
from verify import common,ROOT,run,require,digest,PINS,OLD,OLDER,EXTRA,LEAN,ROCQ

def samples():
    return ['3 1:10 2:00 3:11','3 1:11 2:00 2:01','5 1:111 2:010 2:100 2:010 2:001',
            '5 1:111 1:111 5:110 2:001 2:010','3 2:110 1:000 3:001',
            '5 1:111 2:010 2:001 2:000','5 1:11',case(5,17)]

def render(rows,lean):
    out=['import Exceptions','open RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar Exceptions'] if lean else [
        'From Stdlib Require Import List Arith Lia.','Import ListNotations.',
        'Require Import RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar Exceptions.']
    line=out.append
    def arr(values):
        return '['+(', ' if lean else ';').join(map(str,values))+']'
    for seq,(request,answer) in enumerate(rows):
        names=request.split()
        n=int(names[0])
        ids,letters=zip(*[(int(k)-1,x) for k,x in [z.split(':') for z in names[1:]]])
        i=ids[0]
        m=len(ids)
        t=len(letters[0])
        bits=arr([arr(['true' if x=='1' else 'false' for x in word]) for word in letters])
        line('')
        X,Y,D=(f'{s}{seq}' for s in ['input','script','menu'])
        if lean:
            line(f'def {X} (k : Nat) : Nat := {arr(ids)}[k]?.getD 0')
            line(f'def {Y} (k a : Nat) : Bool := ({bits}[k]?.getD [])[a]?.getD false')
            line(f'def {D} : Scope := fun j r => ∃ k, k<{m} ∧ j={X} k ∧ r={Y} k')
        else:
            line(f'Definition {X} (k : nat) : nat := nth k {arr(ids)} 0.')
            line(f'Definition {Y} (k a : nat) : bool := nth a (nth k {bits} []) false.')
            line(f'Definition {D} : Scope := fun j r => exists k,k<{m} /\\ j={X} k /\\ r={Y} k.')
        def alt(a):
            flag='allOn' if a is None else f'(Skip {a})'
            return f'Alternative {n} {t} {flag} {D} ({X} 0) ({Y} 0)'
        def present(a,slot):
            k=1 if a==0 else 0
            flag='allOn' if a is None else f'(Skip {a})'
            goal=alt(a)
            nm=f'pass_{seq}_'+('all' if a is None else str(a))
            expr=f'trace_law {n} {t} {flag} {k} ({X} 0) ({Y} 0) ({X} {slot}) ({Y} {slot})'
            if lean:
                line(f'theorem {nm} : {goal} := by')
                line(f'  have hn : 3 ≤ {n} := by decide')
                line(f'  have hi : {X} 0 < {n} := by decide')
                line(f'  have hj : {X} {slot} < {n} := by decide')
                line(f'  have d : {X} 0 ≠ {X} {slot} := by decide')
                line(f'  refine ⟨_,hj,d,{Y} {slot},⟨{slot},by decide,rfl,rfl⟩,?_⟩')
                line(f'  apply ({expr} hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr')
                line('  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩')
            else:
                line(f'Lemma {nm} : {goal}.')
                line(f'Proof. assert (hi : {X} 0<{n}) by (apply Nat.ltb_lt;reflexivity).')
                line(f'  assert (hj : {X} {slot}<{n}) by (apply Nat.ltb_lt;reflexivity).')
                line(f'  assert (diff : {X} 0<>{X} {slot}) by discriminate.')
                line(f'  assert (wk : Watched {t} {flag} {k}) by (split;[unfold ltN;lia|reflexivity]).')
                line(f'  exists ({X} {slot}). split;[exact hj|]. split;[exact diff|]. exists ({Y} {slot}).')
                line(f'  split;[exists {slot};split;[lia|split;reflexivity]|].')
                line(f'  apply (proj2 ({expr} ltac:(unfold leN,three;lia) wk hi hj diff)).')
                line('  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.')
        def excluded(a):
            nm=f'fail_{seq}_'+('all' if a is None else str(a))
            misses=[]
            for j,w in zip(ids,letters):
                if j==i:misses.append(None);continue
                for k,x in enumerate(letters[0]):
                    if k==a:continue
                    b=int(x)
                    y=(i+(1 if b else -1))%n
                    if y!=j or w[k]==x:
                        misses.append((k,y,1 if y!=j else 2));break
                else:raise ValueError('reader denied an actual witness')
            if lean:
                line(f'theorem {nm} : ¬ {alt(a)} := by')
                line(f'  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩')
                line('  subst j;subst r')
                for j,v in enumerate(misses):
                    line('  cases u')
                    if v is None:line('  case zero => exact d rfl')
                    else:
                        k,y,z=v
                        lhs=f'({X} {j}) ≠ {y}' if z==1 else f'{Y} {j} {k} ≠ '+('true' if letters[0][k]=='0' else 'false')
                        line(f'  case zero =>')
                        line(f'    have eq := (edge_law {n} ({X} 0) ({X} {j}) ({Y} 0 {k}) ({Y} {j} {k}) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c {k} ⟨by unfold ltN; decide,rfl⟩)')
                        line(f'    exact (show {lhs} by decide) eq.{z}')
                    line('  rename_i u')
                line('  omega')
            else:
                line(f'Lemma {nm} : ~{alt(a)}.')
                line('Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.')
                for j,v in enumerate(misses):
                    if v is None:line('  destruct u as [|u];[exact (d eq_refl)|].')
                    else:
                        k,y,z=v
                        line('  destruct u as [|u].')
                        line(f'  {{ assert (wk : Watched {t} '+('allOn' if a is None else f'(Skip {a})')+f' {k}) by (split;[unfold ltN;lia|reflexivity]).')
                        line(f'    destruct (proj1 (edge_law {n} ({X} 0) ({X} {j}) ({Y} 0 {k}) ({Y} {j} {k}) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c {k} wk)) as [x y].')
                        line('    discriminate '+('x' if z==1 else 'y')+'. }')

                line('  lia. Qed.')
        status,*slots=answer.split()
        if status=='full':present(None,int(slots[0]))
        else:
            excluded(None)
            for a,k in enumerate(map(int,slots)):
                if k:present(a,k)
                else:excluded(a)
        goal=(f'Trap {n} {t} {D} ({X} 0) ({Y} 0)' if status=='trap' else alt(None)
              if status=='full' else f'both (deny ({alt(None)})) (deny ({alt(slots.index("0"))}))')
        term=(f'pass_{seq}_all' if status=='full' else
              f'⟨fail_{seq}_all,fail_{seq}_{slots.index("0")}⟩' if status=='gap' and lean else
              f'(conj fail_{seq}_all fail_{seq}_{slots.index("0")})' if status=='gap' else '')
        if lean:
            line(f'theorem claim_{seq} : {goal} := by')
            if term:line('  exact '+term)
            else:
                line(f'  refine ⟨?_,fail_{seq}_all⟩')
                line(f'  intro u hu; change u<{t} at hu')
                for a in range(t):
                    line('  cases u')
                    line(f'  case zero => exact pass_{seq}_{a}')
                    line('  rename_i u')
                line('  omega')
        else:
            line(f'Theorem claim_{seq} : {goal}.')
            if term:line('Proof. exact '+term+'. Qed.')
            else:
                line(f'Proof. split;[|exact fail_{seq}_all]. intros u hu. unfold ltN in hu.')
                for a in range(t):line(f'  destruct u as [|u];[exact pass_{seq}_{a}|].')
                line('  lia. Qed.')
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
    for name in ('Panel.lean','Panel.v'):(d/name).write_bytes(files[name])
    run(d,'lean','-j2','-DwarningAsError=true','-o','Panel.olean','Panel.lean')
    names=['claim_'+str(i) for i in range(len(rows))]
    (d/'Detail.lean').write_text('import Panel\n'+''.join('#print axioms '+k+'\n' for k in names))
    report=run(d,'lean','-j2','-DwarningAsError=true','Detail.lean').strip()
    lines=report.splitlines()
    require(len(lines)==len(names),'Lean claim count')
    for name,v in zip(names,lines):
        a=re.fullmatch("'"+name+r"' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",v)
        require(a and (not a[1] or set(a[1].split(', '))<={'propext','Quot.sound','Classical.choice'}),v)
    print(report)
    nd=d/'Receipt.ndjson'
    with nd.open('wb') as f:run(d,'leanexport','Panel','--',*names,stream=f)
    h=digest(nd)
    require('Lean default kernel accepts' in run(d,'leanchecker','--from-export',str(nd)),'Lean replay')
    out=run(d,'lean4lean','-v','--import',str(nd))
    require(all(('adding thmDecl '+name) in out for name in names) and h==digest(nd),'lean4lean receipt')
    print('PASS Lean receipt in both readers',h,flush=True)
    run(d,'rocq','c','-q','Panel.v')
    (d/'Detail.v').write_text('Require Panel.\n'+''.join('Print Assumptions Panel.'+k+'.\n' for k in names))
    proof=run(d,'rocq','c','-q','Detail.v')
    require(proof.count('Closed under the global context')==len(names) and 'Axioms:' not in proof,proof)
    run(d,'rocqchk','-silent','Panel')
    print('PASS Rocq receipt and dependency check',digest(d/'Panel.v'),flush=True)


def trials(exes,inputs):
    left,right=(call(x,inputs) for x in exes)
    require(left==right and 'invalid' not in left,'records or builds')
    return list(zip(inputs,left,strict=True))

def sources(rows):
    return {'Panel.lean':render(rows,True).encode(),'Panel.v':render(rows,False).encode()}

if __name__=='__main__':
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        rows=trials([build(d,b) for b in (0,3)],samples())
        for i,(src,reply) in enumerate(rows):print('claim',i,src,'=>',reply)
        files=sources(rows)
        for f,b in files.items():require((ROOT/'examples'/f).read_bytes()==b,'drift '+f)
        prepare(d)
        replay(d,files,rows)
        print('PASS',len(rows),'named menus with exact positive and negative claims.')
        for reason,case0 in [('switched slots',('3 1:10 2:00 3:11','trap 1 2')),
                             ('invented full rival',('3 1:11 2:10','full 1'))]:
            for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                             (False,['rocq','c','-q','Wrong.v'])]:
                p=d/cmd[-1]
                p.write_text(render([case0],lean),encoding='utf8',newline='\n')
                msg=run(d,*cmd,error=True)
                require('expected' in msg.lower() or 'unify' in msg.lower() or 'mismatch' in msg.lower(),msg[:640])
                print('REJECT',reason,p.name,digest(p))
