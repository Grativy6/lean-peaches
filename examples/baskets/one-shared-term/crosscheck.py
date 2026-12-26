"""Check the shared and independent profiles from the same visible grid."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import call,parse,investigate,encode,programs,incoming,verify,unpack
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def samples():
    return ['2 10 00 01 00','3 100 010 001','2 10 01','0 - -','3 000 000 000','3 110 101 011 000',
            '4 0000 0011 0001 0000 0010','3 001','2 00 00 10 01 00',
            encode(17,[0]+[1<<i for i in range(17)]+[0]),encode(1,[0,1]*32),encode(17,[1<<i for i in range(17)])]

def render(rows,lean):
    out=['import CommonTerms','open RunNames LineItems Shortest Withheld Redactions CommonTerms'] if lean else [
        'From Stdlib Require Import List Arith Lia.', 'Import ListNotations.', 'Require Import RunNames LineItems Shortest Withheld Redactions CommonTerms.']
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
    for i,(public,groups,msg,result,steps) in enumerate(rows):
        t,words=parse(msg)
        n=len(words)
        ds,view,row,first=[s+str(i) for s in ('diff','view','reply','slot')]
        a,z,f,g,_=groups
        require(n==a,'dirty count')
        _,sheet=parse(public)
        m=len(sheet)
        require(m==a+z and m>0,'invoice size')
        given,order,inverse=[prefix+str(i) for prefix in ('given','forward','inverse')]
        bits=array(array('true' if x=='1' else 'false' for x in s if x!='-') for s in sheet)
        add('')
        name(order,f)
        name(inverse,g)
        if lean:
            add(f'def {given} (i b : Nat) : Bool := ({bits}[i]?.getD [])[b]?.getD false')
            add(f'def {ds} : Menu := Pull {order} {given}')
        else:
            add(f'Definition {given} (i b : nat) : bool := nth b (nth i {bits} []) false.')
            add(f'Definition {ds} : Menu := Pull {order} {given}.')
        status,*values=result.split()
        require(status=='conflict','the mismatch group cannot contain a complete match')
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
            else:add(f'  exact (Shortest.empty_law {t} {n} {ds} {view}).mpr rfl')
        else:
            add(f'Theorem claim_{i} : {target}.')
            if k:add(f'Proof. exact (proj2 (positive_law {t} {n} {k-1} {ds} {view}) (conj (proj1 (proj2 exhibit_{i})) {lower(0)})). Qed.')
            else:add(f'Proof. exact (proj2 (Shortest.empty_law {t} {n} {ds} {view}) eq_refl). Qed.')
        goal=f'Report {t} {m} {given} {k} {z}'
        conclusion=f'Comparison {t} {m} {given} {k} {z}'
        index=f'Indexing {m} {order} {inverse}'
        tail=f'Survivors {t} {a} {z} {ds}'
        if lean:
            add(f'theorem report_{i} : {goal} := by')
            add(f'  have checked : {index} := by')
            add(f'    intro b h;change b<{m} at h')
            add(f'    iterate {m}')
            add('      cases b')
            add('      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩')
            add('      rename_i b')
            add('    omega')
            add(f'  have rest : {tail} := by')
            add('    intro j b hj hi hb')
            add(f'    change {a}≤j at hj;change j<{m} at hi;change b<{t} at hb')
            if a:
                add(f'    iterate {a}')
                add('      cases j')
                add('      case zero => omega')
                add('      rename_i j')
            if z:
                add(f'    iterate {z}')
                add('      cases j')
                add('      case zero =>')
                loop(t,'        ')
                add('        omega')
                add('      rename_i j')
            add('    omega')
            add(f'  exact issue_law {t} {a} {z} {order} {inverse} {given} {k} (show 0<{m} by decide)')
            add(f'    checked ⟨{view},claim_{i}⟩ rest')
        else:
            add(f'Theorem report_{i} : {goal}.')
            add(f'Proof. assert (checked : {index}).')
            add('  { intros b h. unfold ltN in h.')
            add(f'    do {m} (destruct b as [|b];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|split;reflexivity]]|]).')
            add('    lia. }')
            add(f'  assert (rest : {tail}).')
            add('  { intros j b hj hi hb. unfold ltN,leN,addN in hj,hi,hb.')
            if a:add(f'    do {a} (destruct j as [|j];[lia|]).')
            if z and t:
                add(f'    do {z} (destruct j as [|j];[do {t} (destruct b as [|b];[reflexivity|]);lia|]).')
            add('    lia. }')
            add(f'  apply (issue_law {t} {a} {z} {order} {inverse} {given} {k} ltac:(unfold ltN,zero,addN;lia) checked).')
            add(f'  - exists {view}. exact claim_{i}.')
            add('  - exact rest. Qed.')
        if lean:
            add(f'theorem comparison_{i} : {conclusion} := by')
            add(f'  exact CommonTerms.compare_law {t} {m} {given} {k} {z} (show 0<{m} by decide) report_{i}')
        else:
            add(f'Theorem comparison_{i} : {conclusion}.')
            add(f'Proof. exact (CommonTerms.compare_law {t} {m} {given} {k} {z} ltac:(unfold ltN,zero;lia) report_{i}). Qed.')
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
    names=[label+str(i) for label in ['claim_','report_','comparison_'] for i in range(len(rows))]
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


def trials(exes,inputs):
    readers,groupers=exes
    plans=incoming(inputs,groupers)
    mini=costs(readers,[p[-1] for p in plans])
    return [(request,p,*claim) for request,p,claim in zip(inputs,plans,mini,strict=True)]

if __name__=='__main__':
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        rows=trials(programs(d),samples())
        for j,(req,(a,z,f,g,_),_,answer,_) in enumerate(rows):
            print('report',j,'visible fails',a,'survive',z,'core cost',answer.split()[1],flush=True)
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'proof files changed')
        prepare(d)
        replay(d,files,rows)
        print('PASS 12 comparisons, profiles and minima for all positive hidden counts.')
        for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                         (False,['rocq','c','-q','Wrong.v'])]:
            for what,a,b in [('incorrect shared summary','Comparison 2 4 given0 2 2','Comparison 2 4 given0 2 1'),
              ('inflated base cost','Report 2 4 given0 2 2','Report 2 4 given0 3 2'),
              ('duplicate ID','[0, 2, 1, 3]' if lean else '[0;2;1;3]','[0, 2, 1, 1]' if lean else '[0;2;1;1]'),
              ('changed last survivor','[false, true], [false, false]' if lean else '[false;true];[false;false]',
               '[false, true], [true, false]' if lean else '[false;true];[true;false]')]:
                code=render(rows[:1],lean)
                require(a in code,what)
                file=d/cmd[-1]
                file.write_text(code.replace(a,b,1),encoding='utf8',newline='\n')
                msg=run(d,*cmd,error=True)
                require(any(x in msg.lower() for x in ('unify','mismatch','rfl','refl','expected','convertible','type')),msg[:610])
                print('REJECT',what,file.name,digest(file))
