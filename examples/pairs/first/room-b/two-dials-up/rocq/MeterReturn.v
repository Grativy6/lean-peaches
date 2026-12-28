From Stdlib Require Import Arith Lia List ZArith.
Require RowScale NoLongRun AllBases HistoryLift SixGrid QuickSix.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allMap (f : (nat -> nat) -> Prop) := forall p, f p.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition someMap (f : (nat -> nat) -> Prop) := exists p, f p.
Definition plusN (a b : nat) := a+b.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Definition menus (P:list nat -> Prop) := forall ms,P ms.
Definition valid := AllBases.panel.
Definition actual := NoLongRun.realized.
Definition linked := AllBases.synced.
Definition freshRead := AllBases.fresh.
Definition twice (k:nat) := 2*k.
Definition price3 (n:nat) := RowScale.ways n 3.
Definition power6 (d:nat) := 6^d.
Definition agree6 (d i j:nat) := i mod 6^d=j mod 6^d.
Definition trace6 (f:nat -> nat) := HistoryLift.history 6 3 9 (fun d=>6*f d).

Definition PanelLaw : Prop :=
menus (fun ms => implies (valid ms) (allN (fun k =>
  iffP (allN (fun b => implies (leN (twice k) b)
    (iffP (linked ms k b) (actual k b)))) (leN k 1))))
.

Definition FreshLaw : Prop :=
menus (fun ms => implies (valid ms) (allN (fun k =>
  iffP (allN (fun b => implies (leN (twice k) b)
    (iffP (freshRead ms k b) (actual k b)))) (leN k 1))))
.

Definition Decoy : list nat -> nat -> nat -> Prop :=
fun ms k b => both (linked ms k b) (negP (actual k b))
.

Definition SlidingLaw : Prop :=
menus (fun ms => implies (valid ms) (allN (fun k => implies (leN 2 k)
  (someN (fun t => both (ltN 0 t) (someN (fun r => allN (fun j =>
    someN (fun i => both (leN i r)
      (Decoy ms k (plusN k (timesN t (plusN j (timesN k i))))))))))))))
.

Definition ExactAt : nat -> nat -> Prop :=
fun r d => allN (fun i => allN (fun j => iffP
    (agree6 d (price3 (timesN r i)) (price3 (timesN r j))) (agree6 d i j)))
.

Definition ValidStep : nat -> Prop :=
fun r => someN (fun a => both (eqN r (timesN 6 a))
  (either (agree6 1 a 1) (agree6 1 a 5)))
.

Definition GridLaw : Prop :=
allN (fun r => both (iffP (ExactAt r 1) (ValidStep r))
  (iffP (allN (fun d => ExactAt r d)) (ValidStep r)))
.

Definition Allowed : nat -> (nat -> nat) -> Prop :=
fun y f => both (ltN 0 (f 0)) (both
  (allN (fun i => ltN (f i) (f (nextN i))))
  (allN (fun d => agree6 d (price3 (timesN 6 (f d))) y)))
.

Definition Earliest : nat -> (nat -> nat) -> Prop :=
fun y f => both (Allowed y f) (allMap (fun g => implies (Allowed y g)
  (allN (fun d => leN (f d) (g d)))))
.

Definition Size : nat -> nat :=
fun n => plusN (timesN 5 n) 1
.

Definition Limit : nat -> nat :=
fun d => timesN 6 (power6 d)
.

Definition EarliestLaw : Prop :=
allN (fun y => someMap (fun f => both (Earliest y f)
  (allN (fun d => leN (Size (f d)) (Limit d)))))
.

Definition SharpLaw : Prop :=
allN (fun d => someN (fun y => allMap (fun f => implies (Allowed y f)
   (leN (Limit d) (Size (f d))))))
.

Definition FirstLaw : Prop :=
both (negP (actual 3 9)) (someMap (fun f => both (Earliest 512 f)
  (both (trace6 f) (both (eqN (f 1) 5) (both (eqN (f 2) 23) (eqN (f 3) 239))))))
.

Definition Band : nat -> nat -> Prop :=
fun d n => both (leN (plusN (power6 d) 4) (timesN 5 n))
  (leN (Size n) (Limit d))
.

Definition DecodeLaw : Prop :=
allN (fun y => allMap (fun f => implies (Earliest y f)
  (allN (fun d => allN (fun u => iffP (eqN (f d) u)
    (both (Band d u) (agree6 d (price3 (timesN 6 u)) y)))))))
.

Theorem panel_law : PanelLaw.
Proof. intros ms P k. exact (AllBases.exact_panel ms k P). Qed.

Theorem fresh_law : FreshLaw.
Proof. intros ms P k. exact (AllBases.exact_fresh ms k P). Qed.

Theorem sliding_law : SlidingLaw.
Proof. intros ms P k K. exact (AllBases.sliding ms k P K). Qed.

Theorem grid_law : GridLaw.
Proof.
  intro r. split;split.
  - exact (SixGrid.first_necessary r).
  - intro H. exact (SixGrid.all_precisions r H 1).
  - intro H. exact (SixGrid.first_necessary r (H 1)).
  - exact (SixGrid.all_precisions r).
Qed.

Theorem earliest_law : EarliestLaw.
Proof.
  intro y;exists (QuickSix.route y). split.
  - exact (conj (QuickSix.works y) (QuickSix.smallest y)).
  - intro d. unfold leN,Size,Limit,plusN,timesN,power6.
    pose proof (QuickSix.capped y d). pose proof (QuickSix.roof_exact d). lia.
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  intro d;exists (SixGrid.meter (QuickSix.roof d)).
  exact (QuickSix.worst_target d).
Qed.

Theorem first_law : FirstLaw.
Proof.
  split;[exact QuickSix.not512|]. exists (QuickSix.route 512). split.
  - exact (conj (QuickSix.works 512) (QuickSix.smallest 512)).
  - split;[exact (QuickSix.direct 9 _ (QuickSix.works 512))|exact QuickSix.sample512].
Qed.

Theorem decode_law : DecodeLaw.
Proof.
  intros y f [A B] d u.
  assert (L:6^d+4<=5*f d).
  { induction d.
    - pose proof (proj1 A) as H. unfold ltN in H. change (5<=5*f 0);lia.
    - pose proof (QuickSix.keep_digits y f d (S d) A ltac:(lia)) as V.
      apply SixGrid.residue6 in V.
      assert (G:f d<f (S d)) by exact (proj1 (proj2 A) d).
      pose proof (Z.divide_pos_le _ (Z.of_nat (f (S d))-Z.of_nat (f d)) ltac:(lia) V) as H.
      assert (J:Z.of_nat (6^d)=SixGrid.size6 d) by (rewrite Nat2Z.inj_pow;reflexivity).
      rewrite Nat.pow_succ_r'. lia. }
  assert (U:5*f d+1<=6*6^d).
  { pose proof (B _ (QuickSix.works y) d) as E. unfold leN in E.
    pose proof (QuickSix.capped y d). pose proof (QuickSix.roof_exact d). lia. }
  split.
  - unfold eqN. intro E. subst u. exact (conj (conj L U) (proj2 (proj2 A) d)).
  - intros [[I J] V]. unfold leN,plusN,power6,timesN,Size,Limit in I,J.
    unfold plusN,power6,timesN in J.
    assert (T:f d mod 6^d=u mod 6^d).
    { apply (proj1 (SixGrid.same6 d _ _)).
      transitivity (y mod 6^d);[exact (proj2 (proj2 A) d)|symmetry;exact V]. }
    assert (W:Z.of_nat (6^d)=SixGrid.size6 d) by (rewrite Nat2Z.inj_pow;reflexivity).
    unfold eqN. destruct (Nat.lt_trichotomy (f d) u) as [C|[C|C]];try exact C;exfalso.
    + symmetry in T. apply SixGrid.residue6 in T.
      pose proof (Z.divide_pos_le _ (Z.of_nat u-Z.of_nat (f d)) ltac:(lia) T);lia.
    + apply SixGrid.residue6 in T. pose proof (Z.divide_pos_le _ (Z.of_nat (f d)-Z.of_nat u) ltac:(lia) T);lia.
Qed.
