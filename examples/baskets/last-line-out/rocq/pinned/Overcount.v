From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook SameScore.

Definition Meets : nat -> nat -> Menu -> Mark -> Prop :=
fun n m d s => allN (fun i => implies (ltN i n)
   (someN (fun j => both (ltN j m) (both (eqB (d i j) lit) (eqB (s j) lit)))))
.

Definition Minimal : nat -> nat -> Menu -> Family :=
fun n m d s => both (Meets n m d s)
   (eachMark (fun u => implies (Meets n m d u) (implies (EveryQuote.Sub m u s) (EqualOn m u s))))
.

Definition Names : nat -> View -> Mark :=
fun n w j => anyIndex n (fun i => sameN (w i) j)
.

Definition Narrow : Menu -> Mark -> Menu :=
fun d s i j => andB (d i j) (s j)
.

Definition Produces : nat -> nat -> Menu -> Mark -> View -> Prop :=
fun n m d s w => both (Choices n m d w) (EqualOn m (Names n w) s)
.

Definition Replica : nat -> nat -> Menu -> Mark -> nat -> Prop :=
fun n m d s q =>
  both (allN (fun z => implies (ltN z q)
    (someMap (fun w => both (Produces n m d s w)
      (eqN (Serial n m (Narrow d s) w) z)))))
   (allMap (fun w => implies (Produces n m d s w)
     (both (ltN (Serial n m (Narrow d s) w) q)
       (allMap (fun v => implies (Produces n m d s v)
         (iffP (eqN (Serial n m (Narrow d s) w) (Serial n m (Narrow d s) v))
           (allN (fun i => implies (ltN i n) (eqN (w i) (v i))))))))))
.

Definition NamesAt : nat -> nat -> Menu -> Labeling :=
fun n m d z s => someMap (fun w =>
   both (Produces n m d s w) (eqN (Serial n m d w) z))
.

Definition ProductExact : nat -> nat -> Menu -> Prop :=
fun n m d => allN (fun q => iffP (Lists m q (Minimal n m d)) (leN (Volume n m d) q))
.

Definition Saves : nat -> nat -> Menu -> Prop :=
fun n m d => someN (fun q => both (ltN q (Volume n m d)) (Lists m q (Minimal n m d)))
.

Definition Fork : nat -> nat -> Menu -> nat -> nat -> nat -> nat -> Prop :=
fun n m d i j x y => both (ltN i n) (both (ltN j n) (both (neN i j)
   (both (ltN x m) (both (ltN y m) (both (neN x y)
     (both (eqB (d i x) lit) (both (eqB (d j x) lit) (eqB (d i y) lit))))))))
.

Definition Crossing : nat -> nat -> Menu -> Prop :=
fun n m d => someN (fun i => someN (fun j =>
   someN (fun x => someN (fun y => Fork n m d i j x y))))
.

Definition SetAt : View -> nat -> nat -> View :=
fun w i x j => choose (sameN i j) x (w j)
.

Definition Redundant : nat -> nat -> Menu -> View -> View -> Prop :=
fun n m d w v => both (Choices n m d w) (both (Choices n m d v)
   (both (neN (Serial n m d w) (Serial n m d v))
      (EveryQuote.Sub m (Names n v) (Names n w))))
.

Definition Clean : nat -> nat -> Menu -> Prop :=
fun n m d => allN (fun i => allN (fun j =>
    implies (ltN i n) (implies (ltN j n)
      (implies (EveryQuote.Sub m (d i) (d j)) (eqN i j)))))
.

Definition NoSharing : nat -> nat -> Menu -> Prop :=
fun n m d => allN (fun i => allN (fun j => allN (fun x =>
   implies (ltN i n) (implies (ltN j n) (implies (ltN x m)
    (implies (eqB (d i x) lit) (implies (eqB (d j x) lit) (eqN i j))))))))
.

Definition AsQuote : Mark -> Mark :=
fun s j => andB (notB (sameN j zero)) (s (minus j one))
.

Definition NoCandidate : nat -> nat -> Menu -> Prop :=
fun n m d => someN (fun i => both (ltN i n)
   (allN (fun j => implies (ltN j m) (eqB (d i j) off))))
.

Definition NameLaw : Prop :=
allN (fun n => allMap (fun w => allN (fun x =>
  iffP (eqB (Names n w x) lit)
    (someN (fun i => both (ltN i n) (eqN (w i) x))))))
.

Definition DeleteLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s =>
  iffP (Minimal n m d s)
   (both (Meets n m d s) (allN (fun j => implies (ltN j m)
     (implies (eqB (s j) lit) (deny (Meets n m d (Erase s j)))))))))))
.

Definition CoverLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s =>
  iffP (Meets n m d s) (someMap (fun w => Choices n m (Narrow d s) w))))))
.

Definition EmptyLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  iffP (eqN (Volume n m d) zero) (NoCandidate n m d))))
.

Definition UnionLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allMap (fun w =>
  implies (Choices n m d w) (Meets n m d (Names n w))))))
.

Definition FibreLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allMap (fun w =>
  implies (Minimal n m d s)
    (iffP (Produces n m d s w) (Choices n m (Narrow d s) w)))))))
.

Definition MultiplicityLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s =>
  implies (Minimal n m d s) (Replica n m d s (Volume n m (Narrow d s)))))))
.

Definition RangeLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s =>
  implies (Minimal n m d s)
    (someN (fun z => both (ltN z (Volume n m d)) (NamesAt n m d z s)))))))
.

Definition BoundLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  Lists m (Volume n m d) (Minimal n m d))))
.

Definition BuildLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allN (fun i => allN (fun j => allN (fun x => allN (fun y => allMap (fun w =>
  implies (Fork n m d i j x y) (implies (Choices n m d w)
   (Redundant n m d (SetAt (SetAt w j x) i y) (SetAt (SetAt w j x) i x)))))))))))
.

Definition ReadLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allMap (fun w => allMap (fun v =>
  implies (Redundant n m d w v) (Crossing n m d))))))
.

Definition DetectLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  iffP (someMap (fun w => someMap (fun v => Redundant n m d w v)))
    (both (ltN zero (Volume n m d)) (Crossing n m d)))))
.

Definition TwoLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allMap (fun w => allMap (fun v =>
  implies (Redundant n m d w v)
    (either (EqualOn m (Names n v) (Names n w)) (deny (Minimal n m d (Names n w)))))))))
.

Definition ShortLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allMap (fun w => allMap (fun v =>
  implies (Redundant n m d w v)
    (Lists m (minus (Volume n m d) one) (Minimal n m d)))))))
.

Definition IndexLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  implies (deny (Crossing n m d))
    (Indexed m (Volume n m d) (Minimal n m d) (NamesAt n m d)))))
.

Definition ExactLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  iffP (ProductExact n m d) (either (NoCandidate n m d) (deny (Crossing n m d))))))
.

Definition SaveLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  iffP (Saves n m d) (someMap (fun w => someMap (fun v => Redundant n m d w v))))))
.

Definition ReducedLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  implies (Clean n m d) (iffP (ProductExact n m d) (NoSharing n m d)))))
.

Definition ReviewLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun s =>
  iffP (Required t k (successor m) (Bill d) FirstOnly zero (AsQuote s))
    (Meets (Ways t k) m (Rivals t k d) s))))))
.

Definition MinimalLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun s =>
  iffP (PrimeGroup t k (successor m) (Bill d) FirstOnly zero (AsQuote s))
    (Minimal (Ways t k) m (Rivals t k d) s))))))
.

Theorem name_law : NameLaw.
Proof.
  intros n w x. unfold iffP,eqB,lit,Names,sameN. rewrite DecisionTime.any_ok.
  split;intros [i [l e]];exists i;split;try assumption.
  - exact (proj1 (Nat.eqb_eq _ _) e).
  - apply Nat.eqb_eq. exact e.
Qed.

Lemma same m s u (a:Sub m s u) (b:Sub m u s) : EqualOn m s u.
Proof.
  intros j l. specialize (a j l). specialize (b j l).
  unfold implies,eqB,lit in *. destruct (s j),(u j);intuition congruence.
Qed.

Lemma monotone n m d s u (a:Sub m s u) (b:Meets n m d s) : Meets n m d u.
Proof.
  intros i l. destruct (b i l) as [j [h [y on]]].
  exists j. split;[exact h|]. split;[exact y|exact (a _ h on)].
Qed.

Lemma erase_on s j i : Erase s j i=true <-> s i=true /\ j<>i.
Proof. unfold Erase,andB,sameN,notB. rewrite Bool.andb_true_iff,Bool.negb_true_iff,Nat.eqb_neq. reflexivity. Qed.

Theorem delete_law : DeleteLaw.
Proof.
  intros n m d s. split.
  - intros [hit small]. split;[assumption|]. intros j l on left.
    assert (sub:Sub m (Erase s j) s).
    { intros i hi y. exact (proj1 (proj1 (erase_on _ _ _) y)). }
    pose proof (eq_trans (small _ left sub j l) on) as e.
    exact (proj2 (proj1 (erase_on _ _ _) e) eq_refl).
  - intros [hit every]. split;[exact hit|].
    intros u meets sub. apply same;[exact sub|]. intros j l on.
    destruct (u j) eqn:e;[reflexivity|].
    assert (incl:Sub m u (Erase s j)).
    { intros i hi y. apply erase_on. split;[exact (sub _ hi y)|].
      intro v. subst i. unfold eqB,lit in y. congruence. }
    exfalso. exact (every j l on (monotone _ _ _ _ _ incl meets)).
Qed.

Lemma restricted d s i j : Narrow d s i j=true <-> d i j=true /\ s j=true.
Proof. apply Bool.andb_true_iff. Qed.

Theorem cover_law : CoverLaw.
Proof.
  intros n m d s. split.
  - intro all.
    destruct (LineItems.finite_choices n (fun i j => j<m /\ d i j=true /\ s j=true) all) as [w info].
    exists w. intros i l. split;[exact (proj1 (info i l))|].
    exact (proj2 (restricted _ _ _ _) (proj2 (info i l))).
  - intros [w h] i l. exists (w i). split;[exact (proj1 (h _ l))|].
    exact (proj1 (restricted _ _ _ _) (proj2 (h _ l))).
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  intros n m d. split.
  - intro z.
    destruct (anyIndex n (fun i => negb (anyIndex m (d i)))) eqn:a.
    + destruct (proj1 (DecisionTime.any_ok _ _) a) as [i [l e]].
      exists i. split;[exact l|]. apply Bool.negb_true_iff in e. exact (proj1 (DecisionTime.not_exists _ _) e).
    + rewrite DecisionTime.not_exists in a.
      assert (h:forall i,i<n -> exists j,j<m /\ d i j=true).
      { intros i l. apply DecisionTime.any_ok. apply Bool.negb_false_iff. apply a. assumption. }
      destruct (LineItems.finite_choices n _ h) as [w v].
      pose proof (RuleBook.range_law n m d w v) as lt. unfold ltN,eqN,zero in *. lia.
  - intros [i [li no]]. unfold eqN,zero. destruct (Nat.eq_dec (Volume n m d) 0) as [e|ne];[assumption|].
    destruct (fill_law n m d 0 ltac:(unfold ltN;lia)) as [w [h u]].
    pose proof (eq_trans (eq_sym (no _ (proj1 (h i li)))) (proj2 (h i li))) as bad. discriminate.
Qed.

Theorem union_law : UnionLaw.
Proof.
  intros n m d w h i l. exists (w i). split;[exact (proj1 (h _ l))|].
  split;[exact (proj2 (h _ l))|]. apply name_law. exists i. split;[assumption|reflexivity].
Qed.

Lemma unpack n m d s w (h:Choices n m (Narrow d s) w) :
    Choices n m d w /\ Sub m (Names n w) s.
Proof.
  split.
  - intros i l. split;[exact (proj1 (h _ l))|].
    exact (proj1 (proj1 (restricted _ _ _ _) (proj2 (h i l)))).
  - intros j _ member.
    destruct (proj1 (name_law _ _ _) member) as [i [l e]]. unfold eqN in e. subst j.
    exact (proj2 (proj1 (restricted _ _ _ _) (proj2 (h _ l)))).
Qed.

Theorem fibre_law : FibreLaw.
Proof.
  intros n m d s w small. split.
  - intros [ok e] i l. split;[exact (proj1 (ok _ l))|].
    apply restricted. split;[exact (proj2 (ok _ l))|].
    rewrite <- (e _ (proj1 (ok _ l))). apply name_law. exists i. split;[assumption|reflexivity].
  - intro h. destruct (unpack _ _ _ _ _ h) as [ok sub].
    split;[exact ok|exact (proj2 small _ (union_law _ _ _ _ ok) sub)].
Qed.

Theorem multiplicity_law : MultiplicityLaw.
Proof.
  intros n m d s small. split.
  - intros z l. destruct (fill_law n m (Narrow d s) _ l) as [w [h id]].
    exists w. split;[exact (proj2 (fibre_law _ _ _ _ _ small) h)|exact id].
  - intros w h. pose proof (proj1 (fibre_law _ _ _ _ _ small) h) as c.
    split;[exact (RuleBook.range_law _ _ _ _ c)|]. intros v y.
    exact (RuleBook.unique_law _ _ _ _ _ c (proj1 (fibre_law _ _ _ _ _ small) y)).
Qed.

Theorem range_law : RangeLaw.
Proof.
  intros n m d s small.
  destruct (proj1 (cover_law _ _ _ _) (proj1 small)) as [w c].
  pose proof (proj2 (fibre_law _ _ _ _ _ small) c) as a.
  exists (Serial n m d w). split;[exact (RuleBook.range_law _ _ _ _ (proj1 a))|].
  exists w. split;[exact a|reflexivity].
Qed.

Lemma eq_names n m d w v (a:Choices n m d w) (b:Choices n m d v)
    (e:Serial n m d w=Serial n m d v) : EqualOn m (Names n w) (Names n v).
Proof.
  pose proof (proj1 (RuleBook.unique_law _ _ _ _ _ a b) e) as eq.
  apply same.
  - intros j _ on. destruct (proj1 (name_law _ _ _) on) as [i [l id]].
    apply name_law. exists i. split;[exact l|exact (eq_trans (eq_sym (eq _ l)) id)].
  - intros j _ on. destruct (proj1 (name_law _ _ _) on) as [i [l id]].
    apply name_law. exists i. split;[exact l|exact (eq_trans (eq _ l) id)].
Qed.

Lemma same_page n m z d s u (a:NamesAt n m d z s) (b:NamesAt n m d z u) : EqualOn m s u.
Proof.
  destruct a as [w [[cw sw] idw]]. destruct b as [v [[cv sv] idv]].
  intros j l. exact (eq_trans (eq_sym (sw _ l))
    (eq_trans (eq_names _ _ _ _ _ cw cv (eq_trans idw (eq_sym idv)) j l) (sv _ l))).
Qed.

Lemma print_rows n m d : exists v:Menu,forall z,z<Volume n m d -> NamesAt n m d z (v z).
Proof.
  apply (RuleBook.pick_rows (Volume n m d) (NamesAt n m d)).
  intros z l. destruct (fill_law _ _ _ _ l) as [w [c id]].
  exists (Names n w),w. split;[split;[exact c|intros j hj;reflexivity]|exact id].
Qed.

Theorem bound_law : BoundLaw.
Proof.
  intros n m d. destruct (print_rows n m d) as [v h]. exists v.
  intros s small. destruct (range_law n m d s small) as [z [l mem]].
  exists z. split;[exact l|exact (same_page _ _ _ _ _ _ mem (h _ l))].
Qed.

Lemma set_hit w i x : SetAt w i x i=x.
Proof. unfold SetAt,sameN,choose. now rewrite Nat.eqb_refl. Qed.

Lemma set_skip i j w x (e:i<>j) : SetAt w i x j=w j.
Proof. unfold SetAt,sameN,choose. now rewrite (proj2 (Nat.eqb_neq _ _) e). Qed.

Lemma set_ok n m i x d w (c:Choices n m d w) (b:x<m) (yes:d i x=true) :
     Choices n m d (SetAt w i x).
Proof.
  intros j l. destruct (Nat.eq_dec i j) as [e|e].
  - subst j. rewrite set_hit. split;assumption.
  - rewrite set_skip by assumption. exact (c _ l).
Qed.

Theorem build_law : BuildLaw.
Proof.
  intros n m d i j x y w [hi [hj [ne [lx [ly [diff [cx [jx cy]]]]]]]] c.
  pose proof (set_ok _ _ _ _ _ _ c lx jx) as a.
  pose proof (set_ok _ _ _ _ _ _ a ly cy) as left.
  pose proof (set_ok _ _ _ _ _ _ a lx cx) as right.
  split;[exact left|]. split;[exact right|]. split.
  - intro eq. pose proof (proj1 (RuleBook.unique_law _ _ _ _ _ left right) eq i hi) as e.
    rewrite !set_hit in e. exact (diff (eq_sym e)).
  - intros u _ has. destruct (proj1 (name_law _ _ _) has) as [p [hp eq]].
    apply name_law. destruct (Nat.eq_dec i p) as [v|v].
    + subst p. rewrite set_hit in eq. exists j. split;[exact hj|].
      rewrite (set_skip _ _ _ _ ne),set_hit. exact eq.
    + rewrite set_skip in eq by assumption. exists p. split;[exact hp|].
      rewrite set_skip by assumption. exact eq.
Qed.

Theorem read_law : ReadLaw.
Proof.
  intros n m d w v [a [b [ne inc]]].
  destruct (LineItems.finite_search n (fun i => w i<>v i)
    (fun i => match Nat.eq_dec (w i) (v i) with
      | left e => right (fun ne => ne e)
      | right ne => left ne end)) as [[i [l diff]]|all].
  - assert (mem:Names n v (v i)=true).
    { apply name_law. exists i. split;[assumption|reflexivity]. }
    pose proof (inc _ (proj1 (b i l)) mem) as yes.
    destruct (proj1 (name_law _ _ _) yes) as [j [lj e]].
    exists i,j,(v i),(w i). split;[exact l|]. split;[exact lj|].
    split;[intro p;apply diff;exact (eq_trans (f_equal w p) e)|].
    split;[exact (proj1 (b i l))|]. split;[exact (proj1 (a i l))|].
    split;[exact (not_eq_sym diff)|]. split;[exact (proj2 (b i l))|].
    split;[rewrite <- e;exact (proj2 (a j lj))|exact (proj2 (a i l))].
  - exfalso. apply ne. apply (proj2 (RuleBook.unique_law _ _ _ _ _ a b)).
    intros i l. destruct (Nat.eq_dec (w i) (v i)) as [eq|no];[exact eq|exfalso;exact (all i l no)].
Qed.

Lemma comparable n m d w v (no:~Crossing n m d) (a:Choices n m d w) (b:Choices n m d v)
    (inc:Sub m (Names n v) (Names n w)) : Serial n m d w=Serial n m d v.
Proof.
  destruct (Nat.eq_dec (Serial n m d w) (Serial n m d v)) as [e|e];[assumption|].
  exfalso. apply no. exact (read_law _ _ _ _ _ (conj a (conj b (conj e inc)))).
Qed.

Theorem detect_law : DetectLaw.
Proof.
  intros n m d. split.
  - intros [w [v h]]. split;[|exact (read_law _ _ _ _ _ h)].
    exact (Nat.le_lt_trans _ _ _ (Nat.le_0_l _) (RuleBook.range_law _ _ _ _ (proj1 h))).
  - intros [pos [i [j [x [y c]]]]]. destruct (fill_law n m d 0 pos) as [w [ok _]].
    exists (SetAt (SetAt w j x) i y),(SetAt (SetAt w j x) i x).
    exact (build_law _ _ _ _ _ _ _ _ c ok).
Qed.

Theorem two_law : TwoLaw.
Proof.
  intros n m d w v [a [b [_ sub]]].
  destruct (anyIndex m (fun j => xorb (Names n v j) (Names n w j))) eqn:found.
  - right. intro h. apply DecisionTime.any_ok in found. destruct found as [j [l y]].
    pose proof (proj2 h _ (union_law _ _ _ _ b) sub j l) as e.
    rewrite e,Bool.xorb_nilpotent in y. discriminate.
  - left. intros j l. rewrite DecisionTime.not_exists in found. specialize (found j l).
    unfold eqB. destruct (Names n v j),(Names n w j);trivial;discriminate.
Qed.

Lemma bypass n m d w v s (r:Redundant n m d w v) (small:Minimal n m d s) :
    exists z,z<Volume n m d /\ z<>Serial n m d w /\ NamesAt n m d z s.
Proof.
  destruct (range_law n m d s small) as [z [l has]].
  destruct (Nat.eq_dec z (Serial n m d w)) as [e|ne].
  - subst z. destruct r as [a [b [neq sub]]].
    assert (self:NamesAt n m d (Serial n m d w) (Names n w)).
    { exists w. split;[split;[exact a|intros i h;reflexivity]|reflexivity]. }
    pose proof (same_page _ _ _ _ _ _ self has) as link.
    assert (inc:Sub m (Names n v) s).
    { intros j h on. exact (eq_trans (eq_sym (link _ h)) (sub _ h on)). }
    exists (Serial n m d v). split;[exact (RuleBook.range_law _ _ _ _ b)|]. split;[exact (not_eq_sym neq)|].
    exists v. split;[|reflexivity]. split;[exact b|exact (proj2 small _ (union_law _ _ _ _ b) inc)].
  - exists z. split;[exact l|]. split;assumption.
Qed.

Theorem short_law : ShortLaw.
Proof.
  intros n m d w v r.
  pose (p:=Serial n m d w). pose (q:=Volume n m d-1).
  destruct (print_rows n m d) as [book h].
  exists (fun i => book (if Nat.eq_dec i p then q else i)).
  intros s small. destruct (bypass _ _ _ _ _ _ r small) as [z [l [ne atZ]]].
  pose proof (same_page _ _ _ _ _ _ atZ (h z l)) as eq.
  change (z<>p) in ne.
  assert (bound:p<Volume n m d) by exact (RuleBook.range_law _ _ _ _ (proj1 r)).
  destruct (Nat.lt_ge_cases z q) as [low|high].
  - exists z. split;[exact low|]. destruct (Nat.eq_dec z p);[contradiction|exact eq].
  - assert (endSlot:z=q) by (unfold q in *;lia).
    assert (earlier:p<q) by (unfold q in *;lia). subst z.
    exists p. split;[exact earlier|]. destruct (Nat.eq_dec p p);[exact eq|contradiction].
Qed.

Lemma clean_set n m d w (no:~Crossing n m d) (a:Choices n m d w) : Minimal n m d (Names n w).
Proof.
  split;[exact (union_law _ _ _ _ a)|]. intros s hits sub.
  destruct (proj1 (cover_law _ _ _ _) hits) as [v sel].
  destruct (unpack _ _ _ _ _ sel) as [b p].
  assert (inner:Sub m (Names n v) (Names n w)) by exact (fun j l on => sub j l (p j l on)).
  pose proof (eq_names _ _ _ _ _ a b (comparable _ _ _ _ _ no a b inner)) as eq.
  apply same;[exact sub|]. intros j l on. exact (p j l (eq_trans (eq_sym (eq _ l)) on)).
Qed.

Lemma transport n m d s u (small:Minimal n m d s) (e:EqualOn m s u) : Minimal n m d u.
Proof.
  assert (left:Sub m s u) by exact (fun j l on => eq_trans (eq_sym (e _ l)) on).
  split;[exact (monotone _ _ _ _ _ left (proj1 small))|]. intros v hit sub.
  assert (inner:Sub m v s) by exact (fun j l on => eq_trans (e _ l) (sub _ l on)).
  intros j l. exact (eq_trans (proj2 small _ hit inner _ l) (e _ l)).
Qed.

Theorem index_law : IndexLaw.
Proof.
  intros n m d no. split.
  - intros z s [w [[a e] i]]. unfold eqN in i. subst z.
    split;[exact (RuleBook.range_law _ _ _ _ a)|exact (transport _ _ _ _ _ (clean_set _ _ _ _ no a) e)].
  - split.
    + intros z l. destruct (fill_law n m d z l) as [w [c id]].
      exists (Names n w),w. split;[split;[exact c|intros i h;reflexivity]|exact id].
    + split.
      * intros s small. destruct (range_law n m d s small) as [z [_ has]]. exists z. exact has.
      * intros z y s u x j. split.
        -- intro e. unfold eqN in e. subst z. exact (same_page _ _ _ _ _ _ x j).
        -- intro e. destruct x as [w [[a es] iz]]. destruct j as [v [[b eu] iy]].
           assert (inc:Sub m (Names n v) (Names n w)).
           { intros h l on. exact (eq_trans (es h l) (eq_trans (e h l) (eq_trans (eq_sym (eu h l)) on))). }
           exact (eq_trans (eq_sym iz) (eq_trans (comparable _ _ _ _ _ no a b inc) iy)).
Qed.

Lemma exists_dec n (P:nat -> Prop) (dec:forall i,{P i}+{~P i}) :
    {exists i,i<n /\ P i}+{~exists i,i<n /\ P i}.
Proof.
  destruct (LineItems.finite_search n P dec) as [[i [l h]]|all].
  - left. exists i. split;assumption.
  - right. intros [i [l h]]. exact (all i l h).
Qed.

Lemma cross_dec n m d : Crossing n m d \/ ~Crossing n m d.
Proof.
  pose (P:=fun i j x y => Fork n m d i j x y).
  assert (local:forall i j x y,{P i j x y}+{~P i j x y}).
  { intros i j x y. unfold P,Fork,both,ltN,neN,eqB,lit.
    destruct (lt_dec i n),(lt_dec j n),(lt_dec x m),(lt_dec y m);
      try (right;tauto).
    destruct (Nat.eq_dec i j),(Nat.eq_dec x y);try (right;tauto).
    destruct (d i x),(d j x),(d i y);try (right;intuition discriminate).
    left. repeat split;assumption. }
  assert (dec:{exists i,i<n /\ exists j,j<n /\ exists x,x<m /\ exists y,y<m /\ P i j x y}
            +{~exists i,i<n /\ exists j,j<n /\ exists x,x<m /\ exists y,y<m /\ P i j x y}).
  { repeat (apply exists_dec;intro). apply local. }
  destruct dec as [[i [_ [j [_ [x [_ [y [_ ok]]]]]]]]|no].
  - left. exists i,j,x,y. exact ok.
  - right. intros [i [j [x [y ok]]]]. apply no.
    destruct ok as [a [b [ne [c [f h]]]]]. exists i. split;[exact a|]. exists j. split;[exact b|].
    exists x. split;[exact c|]. exists y. split;[exact f|].
    exact (conj a (conj b (conj ne (conj c (conj f h))))).
Qed.

Lemma cheap n m d w v (h:Redundant n m d w v) : Saves n m d.
Proof.
  pose proof (RuleBook.range_law _ _ _ _ (proj1 h)) as p.
  exists (Volume n m d-1). split;[unfold ltN in *;lia|exact (short_law _ _ _ _ _ h)].
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros n m d. split.
  - intro cost. destruct (Nat.eq_dec (Volume n m d) 0) as [z|ne].
    + left. exact (proj1 (empty_law _ _ _) z).
    + right. intro overlap.
      assert (pos:Volume n m d>0) by lia.
      destruct (proj2 (detect_law n m d) (conj pos overlap)) as [w [v r]].
      destruct (cheap _ _ _ _ _ r) as [q [l c]]. exact (proj1 (Nat.lt_nge _ _) l (proj1 (cost q) c)).
  - intros [none|disjoint].
    + pose proof (proj2 (empty_law _ _ _) none) as z. unfold eqN,zero in z.
      intro q. split;[intro;unfold leN;lia|]. intro bound.
      exists (fun _ _ => false). intros s valid. destruct (range_law _ _ _ _ valid) as [i [l h]].
      exfalso. unfold ltN in l. lia.
    + intro q. exact (space_law _ _ _ _ q (index_law _ _ _ disjoint)).
Qed.

Theorem save_law : SaveLaw.
Proof.
  intros n m d. split.
  - intros [q [l c]]. apply (proj2 (detect_law _ _ _)). split;[unfold ltN,zero in *;lia|].
    destruct (cross_dec n m d) as [yes|no];[assumption|].
    pose proof (proj1 (space_law _ _ _ _ q (index_law _ _ _ no)) c) as bound.
    exfalso. unfold leN,ltN in *. lia.
  - intros [w [v r]]. exact (cheap _ _ _ _ _ r).
Qed.

Theorem reduced_law : ReducedLaw.
Proof.
  intros n m d clean. split.
  - intros exactProduct i j x li lj lx a b.
    destruct (proj1 (exact_law _ _ _) exactProduct) as [[p [hp blank]]|none].
    + assert (sub:forall z,Sub m (d p) (d z)).
      { intros z y hy on. pose proof (eq_trans (eq_sym (blank _ hy)) on). discriminate. }
      exact (eq_trans (eq_sym (clean p i hp li (sub i))) (clean p j hp lj (sub j))).
    + destruct (Nat.eq_dec i j) as [e|ne];[exact e|].
      apply (clean i j li lj). intros y ly yes.
      destruct (Nat.eq_dec x y) as [eq|diff];[subst y;exact b|].
      exfalso. apply none. exists i,j,x,y. exact (conj li (conj lj (conj ne (conj lx (conj ly
        (conj diff (conj a (conj b yes)))))))).
  - intro ns. apply (proj2 (exact_law _ _ _)). right.
    intros [i [j [x [y [hi [hj [ne [lx [_ [_ [a [b _]]]]]]]]]]]].
    exact (ne (ns i j x hi hj lx a b)).
Qed.

Lemma lifted_row s i : AsQuote s (S i)=s i.
Proof. unfold AsQuote,minus,one. replace (S i-1) with i by lia. reflexivity. Qed.

Lemma need_iff t k m d s q (rel:forall j,j<m -> q (S j)=s j) :
    Required t k (S m) (Bill d) FirstOnly 0 q <-> Meets (Ways t k) m (Rivals t k d) s.
Proof.
  split.
  - intros req b l.
    assert (happy:Accepts (Ways t k) m (Rivals t k d) (Rivals t k d b)=true).
    { apply (proj2 (witness_law _ _ _ _)). exists b. split;[exact l|intros y hy v;exact v]. }
    destruct (SameScore.probe_law m (Rivals t k d b)) as [ord matchRow].
    destruct (req _ ord (proj2 (sample_law _ _ _ _ _) happy)) as [[|j] [lj [on before]]].
    + exfalso. exact (Nat.lt_irrefl _ before).
    + pose proof (proj2 (Nat.succ_lt_mono _ _) lj) as hj.
      assert (bit:Early (TryFirst m (Rivals t k d b)) j=true) by (apply Nat.ltb_lt;exact before).
      exists j. split;[exact hj|].
      split;[exact (eq_trans (eq_sym (matchRow j hj)) bit)|exact (eq_trans (eq_sym (rel j hj)) on)].
  - intros hit r ord done.
    destruct (proj1 (witness_law _ _ _ _) (proj1 (SameScore.decision_law _ _ _ _ _ ord) done)) as [b [l all]].
    destruct (hit b l) as [j [hj [has on]]].
    exists (S j). split;[exact (proj1 (Nat.succ_lt_mono _ _) hj)|].
    split;[exact (eq_trans (rel _ hj) on)|apply Nat.ltb_lt;exact (all j hj has)].
Qed.

Theorem review_law : ReviewLaw.
Proof. intros t k m d s. apply need_iff. intros j l. apply lifted_row. Qed.

Lemma focus t k m d : Focus t k (S m) (Bill d) FirstOnly 0.
Proof.
  split;[|split;[apply Nat.lt_0_succ|reflexivity]]. split.
  - intros a _ _. exists 0. split;[apply Nat.lt_0_succ|]. split;[reflexivity|]. intros x l y. reflexivity.
  - intros i _ on. apply Nat.eqb_eq in on. change (i=0) in on. subst i.
    exists (fun _ => false). split;[rewrite nil_size;apply Nat.le_0_l|].
    split;[intros x hx v;reflexivity|]. intros j _ ne _. apply Nat.eqb_neq. exact (not_eq_sym ne).
Qed.

Lemma group_ok m (q:Mark) (blank:q 0=false) : Group (S m) FirstOnly q.
Proof. intros [|j] _ on;[unfold eqB,lit in on;congruence|reflexivity]. Qed.

Lemma denied t k m d s q (blank:q 0=false) (rel:forall j,j<m -> q (S j)=s j) :
    Gate t k (S m) (Bill d) FirstOnly 0 q=false <-> Meets (Ways t k) m (Rivals t k d) s.
Proof.
  exact (iff_trans (iff_sym (group_law _ _ _ _ _ _ _ (focus t k m d) (group_ok _ _ blank)))
    (need_iff _ _ _ _ _ _ rel)).
Qed.

Lemma erased s j i : Erase (AsQuote s) (S j) (S i)=Erase s j i.
Proof. unfold Erase. rewrite lifted_row. reflexivity. Qed.

Theorem minimal_law : MinimalLaw.
Proof.
  intros t k m d s.
  assert (head:AsQuote s 0=false) by reflexivity.
  pose proof (denied t k m d s (AsQuote s) head (fun j _ => lifted_row s j)) as a.
  pose (cut:=fun j => denied t k m d (Erase s j) (Erase (AsQuote s) (S j)) eq_refl (fun i _ => erased s j i)).
  split.
  - intros [_ [hit need]]. apply (proj2 (delete_law _ _ _ _)).
    split;[exact (proj1 a hit)|]. intros j hj on keep.
    pose proof (need (S j) (proj1 (Nat.succ_lt_mono _ _) hj) (eq_trans (lifted_row s j) on)) as e.
    pose proof (eq_trans (eq_sym e) (proj2 (cut j) keep)). discriminate.
  - intro small. destruct (proj1 (delete_law _ _ _ _) small) as [hit need].
    split;[apply group_ok;assumption|]. split;[exact (proj2 a hit)|].
    intros [|j] l on;[discriminate|].
    specialize (need j (proj2 (Nat.succ_lt_mono _ _) l) (eq_trans (eq_sym (lifted_row s j)) on)).
    unfold eqB,lit,successor,zero.
    destruct (Gate t k (S m) (Bill d) FirstOnly 0 (Erase (AsQuote s) (S j))) eqn:e;[reflexivity|].
    exfalso. exact (need (proj1 (cut j) e)).
Qed.
