From Stdlib Require Import Arith PeanoNat Lia.
Require CompareSeven.

Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allMap (f : (nat -> nat) -> Prop) := forall p, f p.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition plusN (a b : nat) := a+b.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Definition tested := CompareSeven.tested.
Definition oddK := Nat.Odd.
Definition surviving := CompareSeven.deep.
Definition demand := CompareSeven.index.
Definition power d := 2^d.

Definition IndividualLaw : Prop :=
allN (fun m => iffP (surviving m)
  (both (leN 28 m) (someN (fun u => both (oddK u) (tested m u (demand m))))))
.

Definition InheritedLaw : Prop :=
allN (fun m => allN (fun n => implies (surviving m) (implies (surviving n)
  (implies (ltN m n) (leN (timesN 2 m) (plusN n 22))))))
.

Definition IntervalLaw : Prop :=
allN (fun m => allN (fun n => allN (fun u => allN (fun v => allN (fun d =>
  implies (leN 28 m) (implies (leN (plusN m 6) n)
    (implies (tested m u d) (implies (tested n v d) (leN d (plusN n 13))))))))))
.

Definition TighterLaw : Prop :=
allN (fun m => allN (fun n => implies (surviving m) (implies (surviving n)
  (implies (ltN m n) (leN (timesN 2 m) (plusN n 17))))))
.

Definition SequenceLaw : Prop :=
allMap (fun f => allN (fun t =>
  implies (allN (fun i => implies (leN i t) (surviving (f i))))
    (implies (allN (fun i => implies (ltN i t) (ltN (f i) (f (nextN i)))))
      (leN (plusN 17 (timesN 11 (power t))) (f t)))))
.

Theorem individual_law : IndividualLaw.
Proof. exact CompareSeven.accept. Qed.

Theorem inherited_law : InheritedLaw.
Proof. exact CompareSeven.original. Qed.

Theorem interval_law : IntervalLaw.
Proof. exact CompareSeven.short. Qed.

Theorem tighter_law : TighterLaw.
Proof. exact CompareSeven.tighten. Qed.

Theorem sequence_law : SequenceLaw.
Proof. exact CompareSeven.sequence. Qed.
