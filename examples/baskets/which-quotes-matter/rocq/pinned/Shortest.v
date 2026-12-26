From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems.

Definition Pool := nat -> bool.
Definition allPool (p : Pool -> Prop) := forall a,p a.
Definition subtract (x y : nat) := x-y.

Definition minusOne : nat -> nat :=
fun x => subtract x one
.

Definition Start : Pool :=
fun _ => lit
.

Definition Available : nat -> Pool -> nat -> Prop :=
fun m p i => both (ltN i m) (eqB (p i) lit)
.

Definition After : Menu -> Pool -> nat -> Pool :=
fun d p x i => andB (p i) (notB (d i x))
.

Definition Safe : nat -> nat -> nat -> Menu -> Pool -> Prop :=
fun t m k d p => allMap (fun w => someN (fun i =>
  both (Available m p i) (FitsView t k d w i)))
.

Definition Branch : nat -> nat -> nat -> Menu -> Pool -> nat -> Prop :=
fun t m k d p i => both (Available m p i)
  (allN (fun x => implies (ltN x t) (implies (Miss d i x)
    (Safe t m k d (After d p x)))))
.

Definition Prepend : nat -> View -> View :=
fun x w a => choose (sameN a zero) x (w (minusOne a))
.

Definition Delete : nat -> View -> nat -> View :=
fun k w j a => w (Omit k j a)
.

Definition Minimum : nat -> nat -> nat -> Menu -> View -> Prop :=
fun t m k d w => both (Exposes t m k d w)
  (allN (fun q => allMap (fun v => implies (Exposes t m q d v) (leN k q))))
.

Definition Essential : nat -> nat -> nat -> Menu -> View -> Prop :=
fun t m k d w => both (Exposes t m k d w)
  (allN (fun j => implies (ltN j k) (deny (Exposes t m (minusOne k) d (Delete (minusOne k) w j)))))
.

Definition TwoQuotes : Menu :=
fun i x => orB (sameN x zero) (sameN x (successor i))
.

Definition Long : View :=
fun j => successor j
.

Definition Brief : View :=
fun _ => zero
.

Definition AfterLaw : Prop :=
allN (fun m => allMenu (fun d => allPool (fun p => allN (fun i => allN (fun x =>
  iffP (Available m (After d p x) i)
    (both (Available m p i) (eqB (d i x) off)))))))
.

Definition StartLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d =>
  iffP (Safe t m k d Start) (Passes t m k d)))))
.

Definition BaseLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allPool (fun p =>
  iffP (Safe t m zero d p) (someN (Available m p))))))
.

Definition SpendLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allPool (fun p => allN (fun x =>
  implies (ltN x t) (implies (Safe t m (successor k) d p) (Safe t m k d (After d p x)))))))))
.

Definition RestoreLaw : Prop :=
allN (fun t => allN (fun k => allMenu (fun d => allMap (fun w => allN (fun a => allN (fun j =>
  implies (ltN a (successor k)) (implies (eqB (d j (w a)) off)
    (implies (FitsView t k d (Delete k w a) j) (FitsView t (successor k) d w j)))))))))
.

Definition StepLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allPool (fun p => allN (fun i =>
  implies (Available m p i)
    (iffP (Safe t m (successor k) d p) (Branch t m k d p i))))))))
.

Definition ChoiceLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allPool (fun p =>
  iffP (Safe t m (successor k) d p) (someN (Branch t m k d p)))))))
.

Definition ShorterLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allN (fun q =>
  implies (leN q k) (implies (Passes t m k d) (Passes t m q d)))))))
.

Definition PositiveLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allMap (fun w =>
  iffP (Minimum t m (successor k) d w)
    (both (Exposes t m (successor k) d w) (Safe t m k d Start)))))))
.

Definition EmptyLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allMap (fun w =>
  iffP (Minimum t m zero d w) (eqN m zero)))))
.

Definition NecessaryLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allMap (fun w =>
  implies (Minimum t m k d w) (Essential t m k d w))))))
.

Definition UniqueLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allN (fun q => allMenu (fun d =>
  allMap (fun w => allMap (fun v => implies (Minimum t m k d w)
    (implies (Minimum t m q d v) (eqN k q)))))))))
.

Definition ControlLaw : Prop :=
both (Essential three two two TwoQuotes Long)
  (both (Minimum three two one TwoQuotes Brief) (deny (Minimum three two two TwoQuotes Long)))
.

Theorem after_law : AfterLaw.
Proof.
  intros m d p i x. unfold Available,After,both,eqB,lit,andB,notB,iffP,off.
  rewrite Bool.andb_true_iff,Bool.negb_true_iff. tauto.
Qed.

Theorem start_law : StartLaw.
Proof.
  intros t m k d. split;intros h w.
  - destruct (h w) as [i [[hi _] v]]. exists i. exact (conj hi v).
  - destruct (h w) as [i [hi v]]. exists i. exact (conj (conj hi eq_refl) v).
Qed.

Theorem base_law : BaseLaw.
Proof.
  intros t m d p. split.
  - intro h. destruct (h (fun a => a)) as [i [yes _]]. now exists i.
  - intros [i e] w. exists i. split;[assumption|]. intros a h. unfold ltN,zero in h. lia.
Qed.

Theorem spend_law : SpendLaw.
Proof.
  intros t m k d p x hx cover w.
  destruct (cover (Prepend x w)) as [i [hi f]].
  assert (a : d i x=false).
  { apply (f 0);[unfold ltN,successor;lia|exact hx]. }
  exists i. split;[exact (proj2 (after_law _ _ _ _ _) (conj hi a))|].
  intros u hu hv.
  assert (q : Prepend x w (S u)=w u).
  { unfold Prepend,sameN,zero,choose,minusOne,subtract,one. cbn. now rewrite Nat.sub_0_r. }
  specialize (f (S u) ltac:(unfold ltN,successor in *;lia)).
  rewrite q in f. exact (f hv).
Qed.

Theorem restore_law : RestoreLaw.
Proof.
  intros t k d w a j ha first v b hb h.
  destruct (Nat.eq_dec b a) as [e|e];[now subst b|].
  destruct (omit_one k a b hb ha e) as [u [hu z]].
  specialize (v _ hu). unfold Delete in v. rewrite z in v. exact (v h).
Qed.

Theorem step_law : StepLaw.
Proof.
  intros t m k d p i hi. split.
  - intro h. split;[assumption|]. intros x hx _. exact (spend_law _ _ _ _ _ _ hx h).
  - intros [_ branch] w. destruct (item_search t (S k) d w i) as [fits|hit].
    + exists i. exact (conj hi fits).
    + destruct hit as [a [ha [hx u]]].
      destruct (branch _ hx u (Delete k w a)) as [j [live f]].
      destruct (proj1 (after_law _ _ _ _ _) live) as [e yes].
      exists j. exact (conj e (restore_law _ _ _ _ _ _ ha yes f)).
Qed.

Theorem choice_law : ChoiceLaw.
Proof.
  intros t m k d p. split.
  - intro h. destruct (h (fun a=>a)) as [i [hi _]].
    exists i. exact (proj1 (step_law _ _ _ _ _ _ hi) h).
  - intros [i b]. exact (proj2 (step_law _ _ _ _ _ _ (proj1 b)) b).
Qed.

Theorem shorter_law : ShorterLaw.
Proof.
  intros t m k d q h a w. destruct (a w) as [i [hi f]].
  exists i. split;[assumption|]. intros j u.
  apply (f j). unfold ltN,leN in *. lia.
Qed.

Theorem positive_law : PositiveLaw.
Proof.
  intros t m k d w. split.
  - intros [e need]. split;[exact e|].
    apply (proj2 (start_law _ _ _ _)). intro v.
    destruct (finite_search m _ (fit_dec t k d v)) as [[i [hi good]]|bad].
    + exists i. exact (conj hi good).
    + assert (q : Exposes t m k d v).
      { apply (proj1 (view_law _ _ _ _ _)).
        intros [i [hi h]]. exact (bad _ hi h). }
      specialize (need k v q). unfold leN,successor in need. lia.
  - intros [e safe]. split;[exact e|]. intros q v kill.
    destruct (le_lt_dec q k) as [h|h];[|exact h].
    pose proof (shorter_law t m k d q h (proj1 (start_law _ _ _ _) safe) v) as matches.
    exact (False_rect _ (proj2 (view_law _ _ _ _ _) kill matches)).
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  intros t m d w. split.
  - intros [e _]. destruct m as [|m];[reflexivity|].
    destruct (e 0 ltac:(unfold ltN;lia)) as [a [ha _]]. unfold ltN,zero in ha. lia.
  - intro v. unfold eqN,zero in v. subst m. split.
    + intros i h. unfold ltN in h. lia.
    + intros q _ _. unfold leN,zero. lia.
Qed.

Theorem necessary_law : NecessaryLaw.
Proof.
  intros t m k d w [e a]. split;[assumption|].
  intros j h x. specialize (a _ _ x). unfold leN,minusOne,subtract,one in a. unfold ltN in h. lia.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros t m k q d w v [e a] [h b].
  exact (Nat.le_antisymm _ _ (a _ _ h) (b _ _ e)).
Qed.

Theorem control_law : ControlLaw.
Proof.
  assert (long : Essential three two two TwoQuotes Long).
  { split.
    - intros i h. exists i. split;[exact h|]. split.
      + unfold ltN,two,Long,successor,three in *. lia.
      + unfold Miss,eqB,TwoQuotes,Long,sameN,lit,orB,successor. rewrite Nat.eqb_refl. now rewrite Bool.orb_true_r.
    - intros j hj e. destruct (e _ hj) as [a [ha [_ d]]].
      change (a<1) in ha. change (j<2) in hj. replace a with 0 in d by lia.
      destruct j as [|[|j]];[discriminate d|discriminate d|lia]. }
  assert (best : Minimum three two one TwoQuotes Brief).
  { apply (proj2 (positive_law three two 0 _ _)). split.
    - intros i _. exists 0. split;[unfold ltN,successor;lia|]. split;[change (0<3);lia|reflexivity].
    - apply (proj2 (base_law _ _ _ _)). exists 0. split;[unfold ltN,two;lia|reflexivity]. }
  split;[assumption|]. split;[assumption|].
  intro bad. pose proof (unique_law _ _ _ _ _ _ _ bad best) as x. discriminate x.
Qed.
