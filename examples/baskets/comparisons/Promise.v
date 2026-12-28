From Stdlib Require Import Arith.
Require Import Keep.
Definition allN (f : nat -> Prop) := forall n, f n.
Definition implies (p q : Prop) := p -> q.
Definition both (p q : Prop) := p /\ q.
Definition either (p q : Prop) := p \/ q.
Definition deny (p : Prop) := ~ p.
Definition iffP (p q : Prop) := p <-> q.
Definition eqN (i j : nat) := i = j.
Definition leN (i j : nat) := i <= j.
Definition inScope (p : nat) := 7 <= p /\ p <= 101.
Definition existsPlan (f : Plan -> Prop) := exists c, f c.
Definition zero := 0.
Definition eight := 8.
Definition thirtyFour := 34.
Definition lastIndex := 101.
Definition eighteen := 18.
Definition widthTwo := 2.
Definition widthFour := 4.
Definition within (b k : nat) := 2^(b-1) < k /\ k+1 <= 2^b.
Definition StageLaw : Prop :=
allN (fun p => allN (fun k => implies (inScope p)
  (iffP (existsPlan (fun c => both (Proper c p) (both (Keeps c) (Fits c p k))))
    (leN (price p) k))))
.

Definition LockLaw : Prop :=
allN (fun e => iffP (Room e) (either (eqN e eight) (eqN e thirtyFour)))
.

Definition StopLaw : Prop :=
deny (Room zero)
.

Definition FullLaw : Prop :=
allN (fun k => iffP
  (existsPlan (fun c => both (Proper c lastIndex) (both (Keeps c) (Fits c lastIndex k))))
  (leN eighteen k))
.

Definition BitLaw : Prop :=
both (within widthTwo (price eight)) (within widthFour (price thirtyFour))
.

Theorem stageLaw : StageLaw.
Proof. intros p k [l u]. exact (single p k l u). Qed.
Theorem lockLaw : LockLaw.
Proof. exact onlyTwo. Qed.
Theorem stopLaw : StopLaw.
Proof. exact noPerfect. Qed.
Theorem fullLaw : FullLaw.
Proof. exact fullPrice. Qed.
Theorem bitLaw : BitLaw.
Proof. exact noExtraBit. Qed.
