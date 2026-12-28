From Stdlib Require Import Arith PeanoNat ZArith Lia Bool.
Require StepWindow PowerReceipt ThreeBills Metered.
Open Scope nat_scope.

Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition timesN (a b : nat) := a*b.
Definition data := Metered.Counts /\ PowerReceipt.stepData.
Definition extra := Metered.other.
Definition wide k n := PowerReceipt.wide (Z.of_nat k) (Z.of_nat n).
Definition start k d := (2^Z.of_nat d<=Z.of_nat k)%Z.
Definition expense k n c := PowerReceipt.out (Z.of_nat k) (Z.of_nat n) (Z.of_nat c).
Definition basic c := ThreeBills.everywhere (Z.of_nat c).
Definition mid c := ThreeBills.middle (Z.of_nat c).
Definition high c := ThreeBills.late (Z.of_nat c).
Definition trigger k := StepWindow.report (Z.of_nat k).
Definition plan k := StepWindow.protects (Z.of_nat k) 17.
Definition target k n := StepWindow.passes (Z.of_nat k) (Z.of_nat n) 17.
Definition dyadic e := StepWindow.protects (2^Z.of_nat e) 17.
Definition foreverAt e := StepWindow.permanent (Z.of_nat e).

Definition OriginalLaw : Prop :=
implies data (allN (fun k => allN (fun n => implies (extra k n) (expense k n 62))))
.

Definition LongLaw : Prop :=
implies data (allN (fun k => allN (fun n => implies (extra k n)
 (implies (wide k n) (expense k n 24)))))
.

Definition OldLargeLaw : Prop :=
implies data (allN (fun k => allN (fun n => implies (extra k n)
 (implies (start k (timesN 8 1024)) (expense k n 18)))))
.

Definition NewLaw : Prop :=
implies data (allN (fun k => allN (fun n => implies (extra k n)
 (both (expense k n 47) (both (implies (wide k n) (expense k n 9))
 (both (implies (start k 672) (expense k n 2)) (implies (start k 756) (expense k n 0))))))))
.

Definition BasicLaw : Prop :=
allN (fun c => iffP (basic c) (leN 47 c))
.

Definition MidLaw : Prop :=
allN (fun c => iffP (mid c) (leN 9 c))
.

Definition HighLaw : Prop :=
allN (fun c => iffP (high c) (leN 2 c))
.

Definition PlanLaw : Prop :=
allN (fun k => iffP (plan k) (trigger k))
.

Definition DyadicLaw : Prop :=
allN (fun e => iffP (dyadic e)
  (either (both (leN 924 e) (leN e 979)) (leN 1008 e)))
.

Definition PermanentLaw : Prop :=
allN (fun e => iffP (foreverAt e) (leN 1008 e))
.

Definition GapLaw : Prop :=
both (dyadic 979) (both (negP (dyadic 980))
 (both (negP (dyadic 1007)) (dyadic 1008)))
.

Definition HitLaw : Prop :=
implies data (allN (fun k => allN (fun n =>
 implies (extra k n) (implies (trigger k) (target k n)))))
.

Theorem original_law : OriginalLaw.
Proof.
  intros [a b] k n h. pose proof (PowerReceipt.actual a b k n h) as m.
  exact (PowerReceipt.weaker _ _ _ 62 (ThreeBills.simple_guard _ _ m) (PowerReceipt.any _ _ m) ltac:(lia)).
Qed.

Theorem long_law : LongLaw.
Proof.
  intros [a b] k n h w. pose proof (PowerReceipt.actual a b k n h) as m.
  exact (PowerReceipt.weaker _ _ _ 24 (ThreeBills.simple_guard _ _ m) (PowerReceipt.mid _ _ m w) ltac:(lia)).
Qed.

Theorem old_large_law : OldLargeLaw.
Proof.
  intros [a b] k n h large. pose proof (PowerReceipt.actual a b k n h) as m.
  assert (smaller:(2^672<=Z.of_nat k)%Z).
  { eapply Z.le_trans;[|exact large]. apply Z.pow_le_mono_r. lia. change (672<=8192)%Z. lia. }
  exact (PowerReceipt.weaker _ _ _ 18 (ThreeBills.simple_guard _ _ m)
    (PowerReceipt.high _ _ (b k n h) smaller) ltac:(lia)).
Qed.

Theorem new_law : NewLaw.
Proof.
  intros [a b] k n h. pose proof (PowerReceipt.actual a b k n h) as m.
  exact (conj (PowerReceipt.any _ _ m) (conj (PowerReceipt.mid _ _ m)
    (conj (PowerReceipt.high _ _ (b _ _ h)) (PowerReceipt.higher _ _ (b _ _ h))))).
Qed.

Theorem basic_law : BasicLaw.
Proof. intro c. unfold iffP,basic,leN. rewrite ThreeBills.global_price. lia. Qed.

Theorem mid_law : MidLaw.
Proof. intro c. unfold iffP,mid,leN. rewrite ThreeBills.wide_price. lia. Qed.

Theorem high_law : HighLaw.
Proof. intro c. unfold iffP,high,leN. rewrite ThreeBills.high_price. lia. Qed.

Theorem plan_law : PlanLaw.
Proof. intro k. exact (StepWindow.seventeen (Z.of_nat k) ltac:(lia)). Qed.

Theorem dyadic_law : DyadicLaw.
Proof.
  intro e. unfold iffP,dyadic,either,both,leN.
  rewrite StepWindow.dyadic by lia. lia.
Qed.

Theorem permanent_law : PermanentLaw.
Proof. intro e. unfold iffP,foreverAt,leN. rewrite StepWindow.threshold by lia. lia. Qed.

Theorem gap_law : GapLaw.
Proof. unfold GapLaw,both,negP,dyadic. rewrite !StepWindow.dyadic by lia. lia. Qed.

Theorem hit_law : HitLaw.
Proof.
  intros [a b] k n h ok.
  exact (proj2 (StepWindow.seventeen (Z.of_nat k) ltac:(lia)) ok
    (Z.of_nat n) ltac:(lia) (b k n h)).
Qed.
