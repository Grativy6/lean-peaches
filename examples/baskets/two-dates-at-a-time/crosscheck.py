"""Compile each Rust witness as a new Lean and Rocq proof. Zero-based dates."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER,EXTRA
from check import build,call,encode,schedules,parse

def examples():
    return [(17,[(0,k) for k in range(1,17)]),
            (17,list(combinations(range(8),2))+list(combinations(range(8,17),2)))]

def certify(exes,rows):
    inputs=[encode(t,e) for t,e in rows]
    left,right=(call(x,inputs) for x in exes)
    require(left==right,'Rust builds')
    return [(t,e,*parse(r)[:3]) for (t,e),r in zip(rows,left,strict=True)]

def route(t,edges,keep):
    ready={0}
    while len(ready)<t:
        old=len(ready)
        for k in keep:
            a,b=edges[k]
            if (a in ready)!=(b in ready):
                x,y=(a,b) if a in ready else (b,a)
                yield x,y,k,x!=a
                ready.add(y)
        require(len(ready)>old,'supplied tree cannot reach all dates')

def render(xs,lean):
    out=['import Calendar','open RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar'] if lean else [
        'From Stdlib Require Import List Arith Lia.','Import ListNotations.',
        'Require Import RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar.']
    def line(x):out.append(x)
    def vector(name,vs,flag=False):
        kind='Bool' if flag else 'Nat'
        d='false' if flag else '0'
        if lean:line(f'private def {name} (k : Nat) : {kind} := '+str(vs).replace("'","")+f'[k]?.getD {d}')
        else:line(f'Definition {name} (k : nat) : {kind.lower()} := nth k ['+';'.join(map(str,vs))+f'] {d}.')
    def enumerate_dates(kind,size,pad):
        if lean and size and kind!='root':
            proof='exact ⟨by unfold ltN; decide, by unfold ltN; decide⟩' if kind=='valid' else 'rfl'
            line(pad+f'iterate {size}')
            line(pad+'  cases k')
            line(pad+'  case zero => '+proof)
            line(pad+'  rename_i k')
            line(pad+'omega')
        elif lean:
            for i in range(size):
                proof=f'exact h{i}'
                line(pad+'cases k with | zero => '+proof+' | succ k =>')
                pad+=' '
            line(pad+'omega')
        else:
            proof={'valid':'split;apply Nat.ltb_lt;reflexivity','quiet':'reflexivity','root':None}[kind]
            if kind=='root':
                for i in range(size):line('  destruct k as [|k];[exact h'+str(i)+'|].')
            elif size:line(f'  do {size} (destruct k as [|k];[{proof}|]).')
            line('  lia.')
    for seq,(t,edges,status,word,keep) in enumerate(xs):
        a,b,q='a'+str(seq),'b'+str(seq),'word'+str(seq)
        m=len(edges)
        spec=f'{t} {m} {a} {b}'
        line('')
        label = ('Connected. Prove every color equals the root using only the returned tree.'
                 if status=='linked' else 'Split. Admit this turn word and its complement at every input.')
        line(('-- ' + label) if lean else '(* ' + label + ' *)')
        vector(a,[x for x,y in edges])
        vector(b,[y for x,y in edges])
        if status=='split':
            vector(q,['true' if u=='1' else 'false' for u in word],True)
            low=word.index('0')
            high=word.index('1')
            goal=f'both (Checked n {spec} (Phases {q})) (deny (Protected n {t} allOn (Phases {q})))'
        else:goal=f'Enough n {spec}'
        if lean:
            line(f'example (n : Nat) (hn : 3 ≤ n) : {goal} := by')
            line(f'  have fit : FitsDates {spec} := by')
            line(f'    intro k hk; change k<{m} at hk')
            enumerate_dates('valid',m,'    ')
            if status=='split':
                line(f'  have same : Quiet {m} {a} {b} {q} := by')
                line(f'    intro k hk; change k<{m} at hk')
                enumerate_dates('quiet',m,'    ')
                line(f'  exact witness_law n {spec} {q} hn fit same')
                line(f'    ⟨{low},{high},by unfold ltN;decide,by unfold ltN;decide,fun e => Bool.noConfusion (show false=true from e)⟩')
            else:
                line(f'  apply escalate_law n {spec} hn (by unfold leN two;decide) fit')
                line('  intro q quiet')
                line(f'  have root : ∀ k,k<{t} → q 0=q k := by')
                line('    have h0 : q 0=q 0 := rfl')
                for x,y,k,rev in route(t,edges,keep):
                    edge=f'(quiet {k} (by unfold ltN;decide))'
                    if rev:edge='(Eq.symm '+edge+')'
                    line(f'    have h{y} : q 0=q {y} := Eq.trans h{x} {edge}')
                line('    intro k hk')
                enumerate_dates('root',t,'    ')
                line('  exact fun x y hx hy => Eq.trans (Eq.symm (root _ hx)) (root _ hy)')
        else:
            line(f'Example receipt_{seq} (n : nat) (hn : 3<=n) : {goal}.')
            line('Proof.')
            line(f'  assert (fit : FitsDates {spec}).')
            line('  { intros k hk. unfold ltN in hk.')
            enumerate_dates('valid',m,'')
            line('  }')
            if status=='split':
                line(f'  assert (same : Quiet {m} {a} {b} {q}).')
                line('  { intros k hk. unfold ltN in hk.')
                enumerate_dates('quiet',m,'')
                line('  }')
                line(f'  apply (witness_law n {spec} {q} hn fit same).')
                line(f'  exists {low},{high}. unfold both,ltN,deny,eqB. split;[lia|]. split;[lia|].')
                line('  change (false<>true). discriminate.')
            else:
                line(f'  apply (escalate_law n {spec} hn ltac:(unfold leN,two;lia) fit).')
                line(f'  intros q quiet. assert (root : forall k,k<{t} -> q 0=q k).')
                line('  { assert (h0 : q 0=q 0) by reflexivity.')
                for x,y,k,rev in route(t,edges,keep):
                    edge=f'(quiet {k} ltac:(unfold ltN;lia))'
                    if rev:edge='(eq_sym '+edge+')'
                    line(f'  assert (h{y} : q 0=q {y}) by exact (eq_trans h{x} {edge}).')
                line('  intros k hk.')
                enumerate_dates('root',t,'')
                line('  }')
                line('  intros x y hx hy. exact (eq_trans (eq_sym (root _ hx)) (root _ hy)).')
            line('Qed.')
    return '\n'.join(out)+'\n'

def prove(xs,lean,d):
    if lean:
        shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
        for name in [*PINS,LEAN.stem]:
            p=LEAN if name==LEAN.stem else ROOT/'lean/pinned'/(name+'.lean')
            if name in PINS:require(digest(p)==PINS[name],name)
            shutil.copyfile(p,d/p.name)
            run(d,'lean','-j2','-DwarningAsError=true','-o',name+'.olean',p.name)
        cmd=['lean','-j2','-DwarningAsError=true','Grid.lean']
    else:
        require(digest(OLD)==OLDER,'Rocq inputs')
        for p in (OLD,*(ROOT/'rocq/pinned'/(k+'.v') for k in EXTRA),ROCQ):
            if p.stem in EXTRA:require(digest(p)==EXTRA[p.stem][0],p.name)
            shutil.copyfile(p,d/p.name)
            run(d,'rocq','c','-q',p.name)
        cmd=['rocq','c','-q','Grid.v']

    p=d/cmd[-1]
    for desc,group in [('small',xs[:-2]),('seventeen',xs[-2:])]:
        p.write_text(render(group,lean),encoding='utf8',newline='\n')
        if desc=='seventeen':
            require(p.read_bytes()==(ROOT/'examples'/('Seventeen'+p.suffix)).read_bytes(),'illustrated proof')
        run(d,*cmd)
        print('PASS',len(group),desc,'certificate proofs',p.name,digest(p),flush=True)
    for reason,case in [('constant cut',(2,[],'split','01',[])),
                        ('cut crosses an edge',(2,[(0,1)],'split','01',[]))]:
        code=render([case],lean)
        if reason=='constant cut':
            code=code.replace('[false, true]','[false, false]').replace('[false;true]','[false;false]')
        p.write_text(code,encoding='utf8',newline='\n')
        msg=run(d,*cmd,error=True)
        require(('mismatch' in msg.lower() or 'convertible' in msg.lower() or
                 'rfl' in msg.lower() or 'unable to unify' in msg.lower()),msg[:500])
        print('REJECT',reason,p.name,digest(p))

if __name__=='__main__':
    with TemporaryDirectory() as td:
        rows=[case for t in range(2,5) for case in schedules(t)]+examples()
        xs=certify([build(Path(td),opt) for opt in (0,3)],rows)
    print(len(xs),'schedules,',sum(u[2]=='linked' for u in xs),'sufficient for every allowed scope.')
    for lean in [True,False]:
        with TemporaryDirectory() as d:prove(xs,lean,Path(d))
