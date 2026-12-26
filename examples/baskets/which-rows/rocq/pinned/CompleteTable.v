From Stdlib Require Import Arith Bool Lia List.
Require Import RunNames Retired.
Import ListNotations.

Definition Ledger := list (Seen * nat)%type.
Definition allLedger (p : Ledger -> Prop) := forall l, p l.
Definition noRows : Ledger := [].
Definition post (x : Seen) (u : nat) (l : Ledger) := (x,u)::l.
Definition has (l : Ledger) (x : Seen) (v : nat) := In (x,v) l.
Definition gap (n : nat) (x y : Seen) := count n (fun i => x i && negb (y i)).
Fixpoint lower (n : nat) (l : Ledger) (y : Seen) : nat :=
  match l with [] => 0 | (x,u)::ls => Nat.max (u-gap n x y) (lower n ls y) end.
Fixpoint upper (n : nat) (l : Ledger) (y : Seen) : nat :=
  match l with [] => count n y | (x,u)::ls => Nat.min (u+gap n y x) (upper n ls y) end.

Definition Directed : nat -> Rule -> Prop :=
fun n a => allSeen (fun x => allSeen (fun y => leN (a x) (addN (a y) (gap n x y))))
.

Definition Below : nat -> Ledger -> Seen -> nat -> Prop :=
fun n l x u => allSeen (fun y => allN (fun v =>
  implies (has l y v) (leN v (addN u (gap n y x)))))
.

Definition Above : nat -> Ledger -> Seen -> nat -> Prop :=
fun n l x u => both (leN u (count n x)) (allSeen (fun y => allN (fun v =>
  implies (has l y v) (leN u (addN v (gap n x y))))))
.

Definition Consistent : nat -> Ledger -> Prop :=
fun n l => allSeen (fun x => allN (fun u => implies (has l x u) (Above n l x u)))
.

Definition FitsTable : Ledger -> Rule -> Prop :=
fun l a => allSeen (fun x => allN (fun u => implies (has l x u) (eqN (a x) u)))
.

Definition Completion : nat -> Ledger -> Rule -> Prop :=
fun n l a => both (FitsTable l a) (someRule (fun b => Ready n a b))
.

Definition Extends : nat -> Ledger -> Prop :=
fun n l => someRule (fun a => Completion n l a)
.

Definition TriangleLaw : Prop :=
allN (fun n => allSeen (fun x => allSeen (fun y => allSeen (fun z =>
  leN (gap n x z) (addN (gap n x y) (gap n y z))))))
.

Definition RuleLaw : Prop :=
allN (fun n => allRule (fun a => iffP (someRule (fun b => Ready n a b))
  (both (eqN (a empty) zero) (Directed n a))))
.

Definition FenceLaw : Prop :=
allN (fun n => allLedger (fun l => allSeen (fun x => allN (fun u =>
  both (iffP (leN (lower n l x) u) (Below n l x u))
       (iffP (leN u (upper n l x)) (Above n l x u))))))
.

Definition EnvelopeLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Consistent n l)
  (both (Completion n l (lower n l)) (Completion n l (upper n l)))))
.

Definition ExactLaw : Prop :=
allN (fun n => allLedger (fun l => iffP (Extends n l) (Consistent n l)))
.

Definition RowLaw : Prop :=
allN (fun n => allLedger (fun l => allSeen (fun x => allN (fun u =>
  iffP (Extends n (post x u l)) (both (Extends n l)
    (both (leN (lower n l x) u) (leN u (upper n l x))))))))
.

Definition ForcedLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun x => iffP (eqN (lower n l x) (upper n l x))
    (allRule (fun a => allRule (fun b =>
      implies (Completion n l a) (implies (Completion n l b) (eqN (a x) (b x))))))))))
.

Definition LeftView : Seen :=
firstTwo
.

Definition RightView : Seen :=
Join (singleton one) (singleton two)
.

Definition PairLaw : Prop :=
both (Extends three (post LeftView two noRows))
  (both (Extends three (post RightView zero noRows))
    (deny (Extends three (post LeftView two (post RightView zero noRows)))))
.

Theorem triangle_law : TriangleLaw.
Proof.
  intros n x y z. unfold leN,addN,gap.
  induction n as [|n ih]; [reflexivity|].
  cbn [count]. destruct (x n),(y n),(z n);cbn [andb negb];lia.
Qed.

Lemma count_gap n x y : count n x=count n (Meet x y)+gap n x y.
Proof.
  unfold gap,Meet,andB. induction n as [|n ih];[reflexivity|].
  cbn [count]. destruct (x n),(y n);cbn [andb negb];lia.
Qed.

Lemma sub_gap n x y (p : Part n x y) :
    gap n x y=0 /\ count n x + gap n y x=count n y.
Proof.
  unfold gap. induction n as [|n ih];[split;reflexivity|].
  specialize (ih ltac:(intros i h;apply p;unfold ltN in *;lia)).
  pose proof (p n (Nat.lt_succ_diag_r n)) as e. unfold implies,eqB,lit in e.
  cbn [count]. destruct (x n),(y n); cbn [andb negb];first [lia|specialize (e eq_refl);discriminate].
Qed.

Lemma self n x : Part n x x.
Proof. intros i _ h. exact h. Qed.

Theorem rule_law : RuleLaw.
Proof.
  intros n a. pose proof (extension_law n a) as e. unfold iffP in *. rewrite e. split.
  - intros [root u]. split; [exact root|]. intros x y.
    assert (px : Part n (Meet x y) x).
    { intros i _ h. exact (proj1 (proj1 (andb_true_iff _ _) h)). }
    assert (py : Part n (Meet x y) y).
    { intros i _ h. exact (proj2 (proj1 (andb_true_iff _ _) h)). }
    pose proof (proj2 (u _ _ px)).
    pose proof (proj1 (u _ _ py)).
    pose proof (count_gap n x y). unfold leN,addN in *. lia.
  - intros [root c]. split;[exact root|]. intros x y p.
    pose proof (c x y). pose proof (c y x).
    pose proof (sub_gap _ _ _ p). unfold both,leN,addN in *. lia.
Qed.

Lemma lower_iff n l x u : lower n l x <=u <-> Below n l x u.
Proof.
  induction l as [|[z w] l ih].
  - split;[intros _ y v h;contradiction|intro;apply Nat.le_0_l].
  - cbn [lower]. rewrite Nat.max_lub_iff,ih. split.
    + intros [a g] y v h. destruct h as [e|i].
      * inversion e;subst. unfold leN,addN. lia.
      * exact (g _ _ i).
    + intro h. pose proof (h z w (or_introl eq_refl)) as b. unfold leN,addN in b.
      split; [lia|intros y v i; exact (h y v (or_intror i))].
Qed.

Lemma upper_iff n l x u : u<=upper n l x <-> Above n l x u.
Proof.
  induction l as [|[z w] l ih].
  - split.
    + intro b. split;[exact b|intros y v h;contradiction].
    + intro h. exact (proj1 h).
  - cbn [upper]. rewrite Nat.min_glb_iff,ih. split.
    + intros [a g]. split; [exact (proj1 g)|]. intros y v [e|i].
      * inversion e;subst. exact a.
      * exact (proj2 g y v i).
    + intro h. split;[exact (proj2 h z w (or_introl eq_refl))|]. split.
      * exact (proj1 h).
      * intros y v i. exact (proj2 h _ _ (or_intror i)).
Qed.

Theorem fence_law : FenceLaw.
Proof.
  intros n l x u. exact (conj (lower_iff n l x u) (upper_iff n l x u)).
Qed.

Lemma directed_envelopes n l :
    Directed n (lower n l) /\ Directed n (upper n l).
Proof.
  induction l as [|[z w] l [il iu]].
  - split.
    + intros x y. apply Nat.le_0_l.
    + intros x y. pose proof (count_gap n x y).
      assert (t : Part n (Meet x y) y).
      { intros i _ h. exact (proj2 (proj1 (andb_true_iff _ _) h)). }
      pose proof (sub_gap _ _ _ t). unfold leN,addN. cbn [upper]. lia.
  - split.
    + intros x y. pose proof (il x y). pose proof (triangle_law n z x y).
      unfold leN,addN in *. cbn [lower]. lia.
    + intros x y. pose proof (iu x y). pose proof (triangle_law n x y z).
      unfold leN,addN in *. cbn [upper]. lia.
Qed.

Lemma ordered n l (h : Consistent n l) x : lower n l x <= upper n l x.
Proof.
  apply (proj2 (lower_iff _ _ _ _)). intros y v t.
  pose proof (proj2 (upper_iff _ _ _ _) (h y v t)) as w.
  exact (Nat.le_trans _ _ _ w (proj2 (directed_envelopes n l) y x)).
Qed.

Theorem envelope_law : EnvelopeLaw.
Proof.
  intros n l h.
  assert (covers : forall x u, has l x u -> lower n l x=u /\ upper n l x=u).
  { intros x u t.
    pose proof (proj2 (proj1 (upper_iff n l x _) (Nat.le_refl _)) x u t) as g.
    pose proof (proj1 (lower_iff n l x _) (Nat.le_refl _) x u t) as k.
    pose proof (proj1 (sub_gap n _ _ (self n x))) as s.
    pose proof (ordered n l h x). unfold leN,addN in g,k. lia. }
  assert (ue : upper n l empty=0).
  { pose proof (proj1 (proj1 (upper_iff n l empty _) (Nat.le_refl _))) as k.
    unfold leN in k. rewrite blank in k. lia. }
  pose proof (ordered _ _ h empty) as le.
  destruct (directed_envelopes n l) as [d u]. split;split.
  - intros x v t. exact (proj1 (covers _ _ t)).
  - apply (proj2 (rule_law _ _)). split;[unfold eqN,zero;lia|exact d].
  - intros x v t. exact (proj2 (covers _ _ t)).
  - apply (proj2 (rule_law _ _)). exact (conj ue u).
Qed.

Lemma cap n a (r : someRule (fun b => Ready n a b)) x : a x<=count n x.
Proof.
  destruct r as [b h]. pose proof (proj1 h x) as e. unfold eqN,addN in e. lia.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros n l. split.
  - intros [a [f h]] x u t. pose proof (proj2 (proj1 (rule_law n a) h)) as d.
    rewrite <- (f x u t). split;[exact (cap _ _ h x)|].
    intros y v b. rewrite <- (f y v b). apply d.
  - intro h. exists (lower n l). exact (proj1 (envelope_law n l h)).
Qed.

Lemma limits n l a (h : Completion n l a) x :
    lower n l x<=a x /\ a x<=upper n l x.
Proof.
  pose proof (proj2 (proj1 (rule_law n a) (proj2 h))) as d.
  split.
  - apply (proj2 (lower_iff _ _ _ _)). intros y v b. rewrite <- (proj1 h y v b). apply d.
  - apply (proj2 (upper_iff _ _ _ _)). split;[exact (cap _ _ (proj2 h) x)|].
    intros y v b. rewrite <- (proj1 h y v b). apply d.
Qed.

Theorem row_law : RowLaw.
Proof.
  intros n l x u. split.
  - intros [a [h r]].
    assert (e : a x=u) by exact (h _ _ (or_introl eq_refl)).
    assert (c : Completion n l a).
    { split;[intros y w m;exact (h _ _ (or_intror m))|assumption]. }
    split;[exists a;exact c|]. rewrite <- e. exact (limits _ _ _ c x).
  - intros [h [k m]]. pose proof (proj1 (exact_law n l) h) as ok.
    pose proof (proj1 (lower_iff n l x u) k) as lo.
    pose proof (proj1 (upper_iff n l x u) m) as hi.
    apply (proj2 (exact_law _ _)). intros y v [e|old].
    + inversion e;subst. split; [exact (proj1 hi)|].
      intros z w [g|t].
      * inversion g;subst. apply Nat.le_add_r.
      * exact (proj2 hi z w t).
    + split;[exact (proj1 (ok _ _ old))|]. intros z w [e|g].
      * inversion e;subst. exact (lo _ _ old).
      * exact (proj2 (ok _ _ old) _ _ g).
Qed.

Theorem forced_law : ForcedLaw.
Proof.
  intros n l h x. split.
  - intros e a b ha hb. pose proof (limits n l a ha x). pose proof (limits n l b hb x).
    unfold eqN in *. lia.
  - intro u. destruct (envelope_law _ _ (proj1 (exact_law _ _) h)) as [p q].
    exact (u _ _ p q).
Qed.

Lemma singleton_ok n u x (v : u<=count n x) : Extends n (post x u noRows).
Proof.
  apply (proj2 (exact_law _ _)).
  intros y t [e|no];[|contradiction]. inversion e;subst. split; [exact v|].
  intros z w [g|no];[|contradiction]. inversion g;subst. apply Nat.le_add_r.
Qed.

Theorem pair_law : PairLaw.
Proof.
  split;[apply singleton_ok;reflexivity|]. split;[apply singleton_ok;apply Nat.le_0_l|].
  intro h. pose proof (proj1 (exact_law _ _) h) as ok.
  pose proof (proj2 (ok LeftView two (or_introl eq_refl))
    RightView zero (or_intror (or_introl eq_refl))) as bad.
  change (2<=1) in bad. lia.
Qed.
