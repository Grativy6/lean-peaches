From Stdlib Require Import Arith PeanoNat Lia.
Require RowScale OddArithmetic.
Module Rw := RowScale.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Definition oddK k := exists m,k=2*m+1.
Definition warns := Rw.hit.
Definition total := Rw.ways.
Definition power := OddArithmetic.power.
Definition common := Rw.common.
Definition divides := Nat.divide.

Definition Covers : nat -> nat -> Prop :=
fun k c => allN (fun n => implies (warns n k) (divides (nextN n) (timesN (common k) c)))
.

Definition Special : nat -> Prop :=
fun k => someN (fun d => eqN (nextN k) (power d))
.

Definition TriggerLaw : Prop :=
allN (fun n => allN (fun k =>
 iffP (warns n k) (both (ltN k n) (someN (fun b => eqN (total n k) (power b))))))
.

Definition MidLaw : Prop :=
allN (fun k => warns (nextN (timesN 2 k)) k)
.

Definition LocalLaw : Prop :=
allN (fun k => allN (fun c => implies (leN 3 k) (implies (oddK k)
 (iffP (Covers k c) (implies (Special k) (divides 4 c))))))
.

Definition UniformLaw : Prop :=
allN (fun c => iffP (allN (fun k => implies (leN 3 k) (implies (oddK k)
 (Covers k c)))) (divides 4 c))
.

Theorem trigger_law : TriggerLaw.
Proof. intros n k. split;auto. Qed.

Theorem mid_law : MidLaw.
Proof.
  intro k. unfold nextN,timesN.
  replace (S (2*k)) with (2*k+1) by lia. apply Rw.halfway.
Qed.

Theorem local_law : LocalLaw.
Proof.
  intros k c lo [m eq]. subst k. unfold leN in lo.
  unfold iffP, Covers,allN, implies, warns,nextN,divides,timesN,common,Special,someN,eqN,power.
  split.
  - apply Rw.need_four. lia.
  - apply Rw.limit. lia.
Qed.

Theorem uniform_law : UniformLaw.
Proof.
  intro c. split.
  - intro ok. pose proof (local_law 3 c (Nat.le_refl _) (ex_intro _ 1 eq_refl)) as e.
    exact (proj1 e (ok 3 (Nat.le_refl _) (ex_intro _ 1 eq_refl)) (ex_intro _ 2 eq_refl)).
  - intros div k l hi. exact (proj2 (local_law k c l hi) (fun _=>div)).
Qed.
