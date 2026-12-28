From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces.
Import ListNotations.

Definition Frame := list Seen.
Definition size (r : Frame) := length r.
Definition someFrame (p : Frame -> Prop) := exists r, p r.
Definition allFrame (p : Frame -> Prop) := forall r, p r.
Definition center (r : Frame) (x : Seen) := In x (empty :: r).
Definition writeRows (r : Frame) (a : Rule) : Ledger := map (fun x => (x,a x)) r.

Definition Near : nat -> Frame -> Seen -> nat -> Prop :=
fun n r s k => someSeen (fun x => both (center r x) (leN (Dist n x s) k))
.

Definition Covers : nat -> Frame -> nat -> Prop :=
fun n r k => allSeen (fun s => Near n r s k)
.

Definition Works : nat -> Frame -> nat -> nat -> nat -> Prop :=
fun n r p q w => allRule (fun a => implies (Allowed n a)
  (CanPause n (writeRows r a) p q w))
.

Definition FixedSize : nat -> nat -> nat -> nat -> nat -> Prop :=
fun n m p q w => someFrame (fun r =>
  both (leN (size r) m) (Works n r p q w))
.

Definition Tailored : nat -> nat -> nat -> nat -> nat -> Prop :=
fun n m p q w => allRule (fun a => implies (Allowed n a)
  (someFrame (fun r => both (leN (size r) m) (CanPause n (writeRows r a) p q w))))
.

Definition PointLaw : Prop :=
allN (fun n => allFrame (fun r => allSeen (fun s => allN (fun k =>
  iffP (Near n r s k) (allRule (fun a => implies (Allowed n a)
    (leN (Width n (writeRows r a) s) k)))))))
.

Definition BalancedLaw : Prop :=
allN (fun n => allFrame (fun r => allSeen (fun s => allN (fun k =>
  iffP (Near n r s k) (leN (Width n (writeRows r (HalfRule n)) s) k)))))
.

Definition DistanceLaw : Prop :=
allN (fun n => allFrame (fun r => allSeen (fun s =>
  someSeen (fun x => both (center r x)
    (both (eqN (Dist n x s) (Width n (writeRows r (HalfRule n)) s))
       (allSeen (fun y => implies (center r y) (leN (Dist n x s) (Dist n y s)))))))))
.

Definition WorstLaw : Prop :=
allN (fun n => allFrame (fun r => allSeen (fun s => allRule (fun a =>
  implies (Allowed n a) (leN (Width n (writeRows r a) s)
     (Width n (writeRows r (HalfRule n)) s))))))
.

Definition UniformLaw : Prop :=
allN (fun n => allFrame (fun r => allN (fun p => allN (fun q => allN (fun w =>
  iffP (Works n r p q w) (Covers n r (addN (addN p q) w)))))))
.

Definition OrderLaw : Prop :=
allN (fun n => allN (fun m => allN (fun p => allN (fun q => allN (fun w =>
  iffP (Tailored n m p q w) (FixedSize n m p q w))))))
.

Lemma wrote n a (ha : Allowed n a) r : Completion n (writeRows r a) a.
Proof.
  split. 2:exact ha. intros x u mem.
  apply in_map_iff in mem as [y [e _]]. inversion e. reflexivity.
Qed.

Lemma position r a x u (h : Source (writeRows r a) x u) : center r x.
Proof.
  destruct h as [e|m].
  - left. now inversion e.
  - right. apply in_map_iff in m as [i [e h]]. inversion e;subst. assumption.
Qed.

Lemma fromCenter n a (ha : Allowed n a) s r x (m : center r x) :
    Width n (writeRows r a) s <= Dist n x s.
Proof.
  assert (row : exists u, Source (writeRows r a) x u).
  { destruct m as [e|hit].
    - subst x. exists 0. now left.
    - exists (a x). right. unfold writeRows. apply in_map_iff. exists x. now split. }
  destruct row as [u row].
  assert (ok : Extends n (writeRows r a)) by (exists a;exact (wrote _ _ ha r)).
  destruct (anchors _ _ _ _ _ _ ok row row s) as [_ [lo hi]].
  unfold Width,Dist,subN,addN. lia.
Qed.

Lemma closeOne n r s : Near n r s (Width n (writeRows r (HalfRule n)) s).
Proof.
  pose proof (wrote _ _ (proj1 (ceiling_law n)) r) as c.
  assert (ok : Extends n (writeRows r (HalfRule n))) by (exists (HalfRule n); exact c).
  destruct (witness_law n _ ok s) as [x [u [y [v [r1 [r2 [lo [hi _]]]]]]]].
  pose proof (source_value _ _ _ _ _ c r1) as a.
  pose proof (source_value _ _ _ _ _ c r2) as b.
  pose proof (Keep.distance n x s) as m. pose proof (Keep.distance n y s) as k.
  pose proof (Nat.div_mod (count n x) 2 ltac:(lia)).
  pose proof (Nat.div_mod (count n y) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (count n x) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (count n y) 2 ltac:(lia)).
  unfold HalfRule,half in a,b. unfold eqN,addN in lo,hi.
  destruct (Nat.le_gt_cases (Dist n x s) (Dist n y s)) as [z|z].
  - exists x. split. exact (position _ _ _ _ r1).
    unfold leN,Dist,addN,Width,subN in z |- *. lia.
  - exists y. split. exact (position _ _ _ _ r2).
    unfold leN,Dist,addN,Width,subN in z |- *. lia.
Qed.

Theorem balanced_law : BalancedLaw.
Proof.
  intros n r s k. split.
  - intros [x [mem lim]].
    exact (Nat.le_trans _ _ _ (fromCenter _ _ (proj1 (ceiling_law n)) s r x mem) lim).
  - intro h. destruct (closeOne n r s) as [x [m d]].
    exists x. exact (conj m (Nat.le_trans _ _ _ d h)).
Qed.

Theorem distance_law : DistanceLaw.
Proof.
  intros n r s. destruct (closeOne n r s) as [x [m d]].
  pose proof (fromCenter _ _ (proj1 (ceiling_law n)) s r) as bound.
  exists x. split. assumption. split.
  - exact (Nat.le_antisymm _ _ d (bound x m)).
  - intros y h. exact (Nat.le_trans _ _ _ d (bound y h)).
Qed.

Theorem worst_law : WorstLaw.
Proof.
  intros n r s a h. destruct (closeOne n r s) as [x [m d]].
  exact (Nat.le_trans _ _ _ (fromCenter _ _ h s r x m) d).
Qed.

Theorem point_law : PointLaw.
Proof.
  intros n r s k. split.
  - intros [x [m u]] a ok. exact (Nat.le_trans _ _ _ (fromCenter _ _ ok s r x m) u).
  - intro h. exact (proj2 (balanced_law n r s k) (h _ (proj1 (ceiling_law n)))).
Qed.

Theorem uniform_law : UniformLaw.
Proof.
  intros n r p q w. split.
  - intros h s. apply (proj2 (point_law n r s _)). intros a ok.
    assert (e : Extends n (writeRows r a)) by (exists a;exact (wrote _ _ ok r)).
    exact (proj1 (trade_law n _ e p q w) (h a ok) s).
  - intros h a ok.
    assert (e : Extends n (writeRows r a)) by (exists a;exact (wrote _ _ ok r)).
    apply (proj2 (trade_law n _ e p q w)).
    intro s. exact (proj1 (point_law n r s _) (h s) a ok).
Qed.

Theorem order_law : OrderLaw.
Proof.
  intros n m p q w. split.
  - intro tailored. pose proof (proj1 (ceiling_law n)) as ok.
    destruct (tailored _ ok) as [r [len c]]. exists r. split. assumption.
    assert (e : Extends n (writeRows r (HalfRule n))) by (exists (HalfRule n);exact (wrote _ _ ok r)).
    apply (proj2 (uniform_law n r p q w)). intro s.
    exact (proj2 (balanced_law n r s _) (proj1 (trade_law n _ e p q w) c s)).
  - intros [r [len fit]] a ok. exists r. exact (conj len (fit a ok)).
Qed.
