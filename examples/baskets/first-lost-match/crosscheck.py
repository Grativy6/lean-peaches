"""Generate proofs of the first failed review across a proposed copy."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import costs,read_case,project,build,sharp,call,parse,investigate,encode,tools,verify,unpack
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def samples():
    return ['2 1,2,3 1:10 1:01 2:00 1:00',
            '2 1,2,3 1:10 1:01 1:00 1:00',
            '2 1,2 1:10 1:01 2:00 1:00',
            '2 2,1 1:10 1:01 1:00','0 -','0 - 1:-','0 1 2:- 1:-',
            '1 2 4:1 4:0 4:1', '4 1,2,3,4 1:1100 1:0110 1:0011 1:1001 1:0000',
            '3 1,2,3 1:110 1:101 1:011 1:000',
            '4 1,2,3,4 1:1100 1:1010 1:0110 1:0001 1:0000',
            sharp(16,17,17)]

def unpacked(rows):
    return [(j,q,entry) for j,(_,_,parts) in enumerate(rows) for q,entry in enumerate(parts)]

def all_names(rows):
    return ['claim_'+str(i) for i,_ in enumerate(unpacked(rows))]+[
        k+str(j) for j,(_,answer,_) in enumerate(rows) for k in
        (['report_','witness_'] if answer.startswith('loss ') else ['report_'])]

def render(rows,lean):
    out=['import FirstReview','open RunNames LineItems Shortest Withheld Redactions KeepQuotes FirstReview'] if lean else [
        'From Stdlib Require Import List Arith Lia.', 'Import ListNotations.', 'Require Import RunNames LineItems Shortest Withheld Redactions KeepQuotes FirstReview.']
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
    for j,(question,_,_) in enumerate(rows):
        t,originals,labels,retained=read_case(question)
        bits=array(array('true' if x>>b&1 else 'false' for b in range(t)) for x in originals)
        add('')
        add(f'def raw{j} (i b : Nat) : Bool := ({bits}[i]?.getD [])[b]?.getD false' if lean else
            f'Definition raw{j} (i b : nat) : bool := nth b (nth i {bits} []) false.')
        name('groups'+str(j),labels)
        name('kept'+str(j),retained)
    for i,(j,origin,(msg,result,steps)) in enumerate(unpacked(rows)):
        t,words=parse(msg)
        n=len(words)
        ds,view,row,first=[s+str(i) for s in ('diff','view','reply','slot')]
        actual=f'Delta {t-1} raw{j} groups{j} kept{j} {origin}'
        add('')
        add(f'def {ds} : Menu := {actual}' if lean else f'Definition {ds} : Menu := {actual}.')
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
            else:add(f'  exact (Shortest.empty_law {t} {n} {ds} {view}).mpr rfl')
        else:
            add(f'Theorem claim_{i} : {target}.')
            if k:add(f'Proof. exact (proj2 (positive_law {t} {n} {k-1} {ds} {view}) (conj (proj1 (proj2 exhibit_{i})) {lower(0)})). Qed.')
            else:add(f'Proof. exact (proj2 (Shortest.empty_law {t} {n} {ds} {view}) eq_refl). Qed.')
    offset=0
    for j,(question,answer,individual) in enumerate(rows):
        t,originals,_,retained=read_case(question)
        m,r=len(originals),len(retained)
        head,*values=answer.split('|')[0].split()
        stable=head=='stable'
        form=f'{t} h {m} raw{j} groups{j} {r} kept{j}'
        if not stable:
            k,target,mask=map(int,values)
            ix=offset+target-1
        claim=f'Sound {form}' if stable else f'Earliest {form} {k}'
        proof=(f'KeepQuotes.exact_law {form} hh' if stable else f'FirstReview.price_law {form} {k} hh fit')
        add('')
        if lean:
            add(f'theorem report_{j} (h : Nat) (hh : 0<h) : {claim} := by')
            add(f'  have fit : Fits {r} {m} kept{j} := by')
            add(f'    intro b hb; change b<{r} at hb')
            if r:
                add(f'    iterate {r}')
                add('      cases b')
                add('      case zero => unfold ltN;decide')
                add('      rename_i b')
            add('    omega')
            add(f'  apply ({proof}).mpr')
            add('  refine ⟨fit,?_⟩' if stable else
                f'  refine ⟨⟨{target-1},by unfold ltN;decide,view{ix},claim_{ix}⟩,?_⟩')
            add(f'  intro b hb; change b<{m} at hb')
        else:
            add(f'Theorem report_{j} (h : nat) (hh : 0<h) : {claim}.')
            add(f'Proof. assert (fit : Fits {r} {m} kept{j}).')
            add('  { intros b hb. unfold ltN in hb.')
            if r:add(f'    do {r} (destruct b as [|b];[apply Nat.ltb_lt;reflexivity|]).')
            add('    lia. }')
            add(f'  apply (proj2 ({proof})).')
            add('  split;[exact fit|].' if stable else
                f'  split;[exists {target-1};split;[unfold ltN;lia|exists view{ix};exact claim_{ix}]|].')
            add('  intros b hb. unfold ltN in hb.')
        for i,(_,reply,_) in enumerate(individual):
            nm='claim_'+str(offset+i)
            if stable:
                a=f'FirstReview.target_law {t} raw{j} groups{j} {r} kept{j} {i}'
                body=f'exact ({a}).mp {nm}' if lean else f'exact (proj1 ({a}) {nm})'
            elif reply.startswith('match '):
                body=f'exact Or.inl {nm}' if lean else f'left;exact {nm}'
            else:
                amount=reply.split()[1]
                body=(f'exact Or.inr ⟨{amount},⟨view{offset+i},{nm}⟩,by unfold leN;decide⟩' if lean else
                      f'right;exists {amount};split;[exists view{offset+i};exact {nm}|unfold leN;lia]')
            if lean:
                add('  cases b')
                add(f'  case zero => {body}')
                add('  rename_i b')
            else:add(f'  destruct b as [|b];[{body}|].')
        add('  omega' if lean else '  lia. Qed.')
        if not stable:
            e=f'(Screen {t} raw{j} groups{j} {target-1})'
            w=f'(Lift {t} raw{j} {target-1} view{ix})'
            use=f'FirstReview.realize_law {t} h raw{j} groups{j} {r} kept{j} {k} {target-1} view{ix} hh'
            goal=(f'both (InScope {t} h {m} raw{j} groups{j} {e})\n'
                  f'    (both (FitsView (addN {t} h) {k} {e} {w} {target-1})\n'
                  f'      (deny (Has (addN {t} h) {r} {k} (Pull kept{j} {e}) {w})))')
            if lean:
                add(f'theorem witness_{j} (h : Nat) (hh : 0<h) : {goal} := by')
                add(f'  obtain ⟨a,b⟩ := {use}')
                add(f'  exact ⟨screen_law _ _ _ _ _ _,a,(view_law _ _ _ _ _).mpr (b claim_{ix}.1)⟩')
            else:
                add(f'Theorem witness_{j} (h : nat) (hh : 0<h) : {goal}.')
                add(f'Proof. destruct ({use}) as [a b]. split;[apply screen_law|].')
                add(f'  exact (conj a (proj2 (view_law _ _ _ _ _) (b (proj1 claim_{ix})))). Qed.')
        offset+=m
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
    names=all_names(rows)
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




def programs(d):
    return tools(d),[build(d,k,'audit') for k in (0,3)]

def trials(exes,requests):
    pair,audits=exes
    cases=[read_case(q) for q in requests]
    a,b=(call(x,requests) for x in audits)
    require(a==b,'different audit builds')
    out=[]
    for spec,q,answer in zip(cases,requests,a,strict=True):
        costs(q,answer)
        inputs=[project(*spec,i) for i in range(len(spec[1]))]
        individual=projections(pair,inputs) if inputs else []
        for (_request,reply,_),word in zip(individual,answer.split('|')[1].split(),strict=True):
            kind,*v=reply.split()
            label=('by'+str(spec[3][int(v[0])-1]+1) if kind=='match' else v[0]+':'+v[1])
            require(label==word,'projection disagrees with selected target')
        out.append((q,answer,individual))
    return out

def projections(exes,inputs):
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

def controls(rows):
    def change(index,q=None,head=None,missing=False):
        orig,answer,parts=rows[index]
        if head:answer=head+' |'+answer.split('|')[1]
        if missing:
            parts=parts.copy()
            msg,result,steps=parts[-1]
            steps=steps.copy()
            del steps[2]
            parts[-1]=(msg,result,steps)
        return (q or orig,answer,parts)
    return [
        ('visible line changed',change(0,'2 1,2,3 1:00 1:01 2:00 1:00')),
        ('hidden agreement assumed',change(0,'2 1,2,3 1:10 1:01 1:00 1:00')),
        ('substituted quote',change(0,'2 1,2,4 1:10 1:01 2:00 1:00')),
        ('branch missing',change(9,missing=True)),
        ('valid target but cheaper loss elsewhere',change(2,head='loss 2 4 3'))]

if __name__=='__main__':
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        rows=trials(programs(d),samples())
        for j,(q,answer,parts) in enumerate(rows):
            print('report',j,q,'=>',answer,'nodes',sum(len(s) for _,_,s in parts))
        files=sources(rows)
        for f,b in files.items():require((ROOT/'examples'/f).read_bytes()==b,'generated file drift')
        require(b'refine change_pool' in files['Invoice.lean'],'no reused state')
        prepare(d)
        replay(d,files,rows)
        print('PASS',len(rows),'copies,',len(unpacked(rows)),'targets and',len(all_names(rows)),'total audited conclusions.')
        for reason,entry in controls(rows):
            for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                             (False,['rocq','c','-q','Wrong.v'])]:
                p=d/cmd[-1]
                p.write_text(render([entry],lean),encoding='utf8',newline='\n')
                msg=run(d,*cmd,error=True)
                require(any(x in msg.lower() for x in ('mismatch','reflexivity','discriminable','primitive equality','unify','rfl','refl','lia','cannot find witness','decide')) and
                        not any(x in msg.lower() for x in ('unknown identifier','unknown constant','syntax error','unexpected token','was not found')),msg[:800])
                if reason.startswith('valid target'):
                    require(('2 ≤ 1' in msg) if lean else 'Cannot find witness' in msg,msg[:600])
                print('REJECT',reason,p.name,digest(p))
