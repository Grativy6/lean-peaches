"""Generate proof sources for matches, deletion witnesses and global minima."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import build,call,public_request,complete,claims,read_report,parse,investigate,encode,tools,verify,unpack
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def samples():
    return ['3 100 010 001 000','3 100 010 001','3 110 101 011','3 110 101','1 1',
            '0 -','0 - - -','1 0 1','4 1011 0000 1101',encode(16,[1<<k for k in range(16)]+[0])]

def render(rows,lean):
    out=['import Withheld','open RunNames LineItems Shortest Withheld'] if lean else [
        'From Stdlib Require Import List Arith Lia.', 'Import ListNotations.', 'Require Import RunNames LineItems Shortest Withheld.']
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
    if lean:
        add("""private theorem change_pool {t m k : Nat} {d : Menu} {p q : Pool}
    (e : ∀ j,j<m → p j=q j) (a : Safe t m k d p) : Safe t m k d q := by
  intro w
  obtain ⟨j,⟨hj,v⟩,good⟩ := a w
  exact ⟨j,⟨hj,Eq.trans (Eq.symm (e j hj)) v⟩,good⟩""")
    else:
        add("""Lemma change_pool {t m k : nat} {d : Menu} {p q : Pool}
    (e : forall j,j<m -> p j=q j) (a : Safe t m k d p) : Safe t m k d q.
Proof. intro w. destruct (a w) as [j [[hj v] good]].
  exists j. split;[split;[assumption|]|assumption].
  unfold eqB. rewrite <- (e j hj). exact v. Qed.""")
    for i,(msg,result,steps) in enumerate(rows):
        t,words=parse(msg)
        n=len(words)
        ds,view,row,first=[s+str(i) for s in ('diff','view','reply','slot')]
        z=i//2
        q=f'given{z}'
        add('')
        if i%2==0:
            # The leading placeholder is never used to decide a hidden amount.
            # The other cells are the specified visible input, in order.
            bits=array(array('true' if x=='1' else 'false' for x in s) for s in words)
            if lean:add(f'def {q} (i b : Nat) : Bool := ({bits}[i]?.getD [])[b]?.getD false')
            else:add(f'Definition {q} (i b : nat) : bool := nth b (nth i {bits} []) false.')
            fn=f'Public zero {q}'
        else:fn=f'Peak {t} zero {q}'
        if lean:add(f'def {ds} : Menu := {fn}')
        else:add(f'Definition {ds} : Menu := {fn}.')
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
            add(f'theorem exhibit_{i} : {conclusion} := by')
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
            add(f'Theorem exhibit_{i} : {conclusion}.')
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
        # One node per reached set of inspected lines. All active rows
        # agree with the prefix. A shared child may have two different parents.
        def pool(v):return 'Start' if not v else f'pool{i}_{v}'
        def lower(v):return f'lower{i}_{v}'
        parents={}
        for v,q in sorted(steps.items()):
            if v==0:continue
            options=[(v^(1<<x),x) for x in range(t) if v>>x&1 and
                     v^(1<<x) in steps and words[steps[v^(1<<x)]][x]=='1']
            require(options,'unreached node')
            parent,x=parents[v]=options[0]
            term=f'After {ds} {pool(parent)} {x}'
            add((f'def {pool(v)} : Pool := {term}' if lean else
                 f'Definition {pool(v)} : Pool := {term}.'))
        for v,q in sorted(steps.items(),reverse=True):
            remaining=k-1-v.bit_count()
            require(remaining>=0 and 0<=q<n,'bad node')
            goal=f'Safe {t} {n} {remaining} {ds} {pool(v)}'
            lemma='base_law' if remaining==0 else 'choice_law'
            args=f'{t} {n} '+(f'{remaining-1} ' if remaining else '')+f'{ds} {pool(v)}'
            if lean:
                add(f'private theorem {lower(v)} : {goal} := by')
                add(f'  apply ({lemma} {args}).mpr')
                if remaining==0:
                    add(f'  exact ⟨{q},by unfold ltN;decide,rfl⟩')
                    continue
                add(f'  refine ⟨{q},⟨by unfold ltN;decide,rfl⟩,?_⟩')
                add(f'  intro x hx hit; change x<{t} at hx')
            else:
                add(f'Lemma {lower(v)} : {goal}.')
                add(f'Proof. apply (proj2 ({lemma} {args})).')
                if remaining==0:
                    add(f'  exists {q}. split;[unfold ltN;lia|reflexivity]. Qed.')
                    continue
                add(f'  exists {q}. split;[split;[unfold ltN;lia|reflexivity]|].')
                add('  intros x hx hit. unfold ltN in hx.')
            for x in range(t):
                nxt=v|(1<<x)
                go=(words[q][x]=='1' and nxt in steps and nxt!=v)
                if lean:
                    add('  cases x')
                    if not go:add('  case zero => exact Bool.noConfusion (show false=true from hit)')
                    elif parents[nxt]==(v,x):add(f'  case zero => exact {lower(nxt)}')
                    else:
                        add(f'  case zero =>')
                        add(f'    refine change_pool ?_ {lower(nxt)}')
                        add('    intro b hb')
                        loop(n,'    ')
                        add('    omega')
                    add('  rename_i x')
                else:
                    if not go:add('  destruct x as [|x];[discriminate hit|].')
                    elif parents[nxt]==(v,x):add(f'  destruct x as [|x];[exact {lower(nxt)}|].')
                    else:
                        add('  destruct x as [|x].')
                        add(f'  {{ refine (change_pool _ {lower(nxt)}). intros b hb.')
                        loop(n,'    ')
                        add('    lia. }')
            add('  omega' if lean else '  lia. Qed.')
        target=f'Minimum {t} {n} {k} {ds} {view}'
        if lean:
            add(f'theorem claim_{i} : {target} := by')
            if k:add(f'  exact (positive_law {t} {n} {k-1} {ds} {view}).mpr ⟨exhibit_{i}.2.1,{lower(0)}⟩')
            else:add(f'  exact (empty_law {t} {n} {ds} {view}).mpr rfl')
        else:
            add(f'Theorem claim_{i} : {target}.')
            if k:add(f'Proof. exact (proj2 (positive_law {t} {n} {k-1} {ds} {view}) (conj (proj1 (proj2 exhibit_{i})) {lower(0)})). Qed.')
            else:add(f'Proof. exact (proj2 (empty_law {t} {n} {ds} {view}) eq_refl). Qed.')
        if i%2:
            q=f'given{z}'
            left=rows[i-1][1].split()
            match=left[0]=='match'
            target=f'MayMatch {t} {n} zero {q}'
            condition=target if match else f'deny ({target})'
            summary=(f'both ({condition}) (allN (fun r => iffP (Possible {t} {n} zero {q} r) '
                     f'(both (ltN zero r) (leN r {k}))))')
            if lean:
                add(f'theorem report_{z} : {summary} := by')
                add('  constructor')
                if match:add(f'  · exact (match_law _ _ _ _).mpr claim_{i-1}')
                else:
                    add(f'  · intro h')
                    add(f'    have b := (match_law _ _ _ _).mp h')
                    add(f'    exact (find_law _ _ _).mpr ⟨{left[1]},view{i-1},claim_{i-1}⟩ b')
                add(f'  · obtain ⟨u,⟨w,opt⟩,span⟩ := interval_law {t} {n} zero {q} (show 0<{t} by decide) (show 0<{n} by decide)')
                add(f'    have e : u={k} := unique_law _ _ _ _ _ _ _ opt claim_{i}')
                add('    subst u;exact span')
            else:
                add(f'Theorem report_{z} : {summary}.')
                add('Proof. split.')
                if match:add(f'  - exact (proj2 (match_law {t} {n} zero {q}) claim_{i-1}).')
                else:
                    add(f'  - intro h. apply (proj1 (match_law _ _ _ _) ) in h.')
                    add(f'    assert (e : someN (Cost {t} {n} (Public zero {q}))) by (exists {left[1]},view{i-1};exact claim_{i-1}).')
                    add('    exact (proj2 (find_law _ _ _) e h).')
                add(f'  - destruct (interval_law {t} {n} zero {q} ltac:(unfold ltN,zero;lia) ltac:(unfold ltN,zero;lia)) as [u [[w opt] span]].')
                add(f'    pose proof (unique_law _ _ _ _ _ _ _ opt claim_{i}) as e. unfold eqN in e. subst u. exact span. Qed.')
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
    for name in ('Invoice.lean','Invoice.v'):(d/name).write_bytes(files[name])
    run(d,'lean','-j2','-DwarningAsError=true','-o','Invoice.olean','Invoice.lean')
    names=['claim_'+str(i) for i in range(len(rows))]+['report_'+str(i) for i in range(len(rows)//2)]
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




def costs(exes,inputs):
    pro,read=exes
    top=[investigate(*parse(x)) for x in inputs]
    for tool in read:require(call(tool,inputs)==top,'price disagreement')
    targets=[i for i,answer in enumerate(top) if answer.startswith('conflict ') and int(answer.split()[1])]
    msgs=[str(int(top[i].split()[1])-1)+' '+inputs[i] for i in targets]
    certs=[{} for _ in inputs]
    if msgs:
        left,right=(call(tool,msgs) for tool in pro)
        require(left==right,'tree builds')
        for i,tree in zip(targets,left,strict=True):
            t,words=parse(inputs[i])
            verify(t,words,int(top[i].split()[1])-1,tree)
            certs[i]=unpack(tree)
    return list(zip(inputs,top,certs,strict=True))

def sources(rows):
    return {'Invoice.lean':render(rows,True).encode(),'Invoice.v':render(rows,False).encode()}

def programs(d):
    return tools(d),[build(d,k,'veil') for k in (0,3)]

def trials(programs,inputs):
    search,veil=programs
    reports,other=(call(tool,inputs) for tool in veil)
    require(reports==other,'two builds')
    requests=[]
    for req,answer in zip(inputs,reports,strict=True):
        forms=claims(answer,req)
        requests.extend([complete(req,'0'*len(forms[0][1])),complete(req,forms[0][1])])
    rows=costs(search,requests)
    for j,answer in enumerate(reports):
        tag,high,_=read_report(answer)
        require((tag=='open')==rows[2*j][1].startswith('match'),'visible answer')
        require(rows[2*j+1][1].startswith(f'conflict {high} '),'upper endpoint')
    return rows,reports

if __name__=='__main__':
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        rows,reports=trials(programs(d),samples())
        for j,r in enumerate(reports):print(f'report_{j}',r[:145])
        files=sources(rows)
        for f,b in files.items():require((ROOT/'examples'/f).read_bytes()==b,'generated file drift')
        prepare(d)
        replay(d,files,rows)
        print('PASS 20 component results and 10 paired range reports.')
        for reason in ('larger limit','false certain conflict','different visible bit'):
            for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                             (False,['rocq','c','-q','Wrong.v'])]:
                p=d/cmd[-1]
                source=render(rows[:2],lean)
                if reason=='larger limit':
                    a,b='(leN r 4)','(leN r 5)'
                elif reason=='false certain conflict':
                    a,b='both (MayMatch 4 4 zero given0)','both (deny (MayMatch 4 4 zero given0))'
                else:
                    a,b=('[false, false, false, false]','[false, true, false, false]') if lean else (
                         '[false;false;false;false]','[false;true;false;false]')
                require(source.count(a)==1,'control target')
                p.write_text(source.replace(a,b),encoding='utf8',newline='\n')
                msg=run(d,*cmd,error=True)
                require(any(x in msg.lower() for x in ('mismatch','reflexivity','unify','rfl','refl','expected','convertible','type')),msg[:560])
                print('REJECT',reason,p.name,digest(p))
