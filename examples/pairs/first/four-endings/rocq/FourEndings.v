From Stdlib Require Import Arith Lia.
Require Walk CountFour ReturnCounts PrefixPrice.
Definition allN (p:nat->Prop) := forall i,p i.
Definition someN (p:nat->Prop) := exists i,p i.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition eqN (x y:nat) := x=y.
Definition addN := Nat.add.
Definition mulN := Nat.mul.
Definition subN := Nat.sub.
Definition leN (x y:nat) := x<=y.
Definition words t := 4^t.
Definition pays := ReturnCounts.cost.
Definition agrees (b t i j : nat) := exists v,
  PrefixPrice.atWord b t (i+4^t*j) v /\ PrefixPrice.atWord b t i v.
Definition tested := PrefixPrice.work.

Definition chosen : nat -> Prop :=
  fun b => either (eqN b 59) (eqN b 78)
.

Definition lost : nat -> nat -> nat -> Prop :=
  fun b t n => pays b t 1 0 n
.

Definition pending : nat -> nat -> nat -> Prop :=
  fun b t n => pays b t 0 1 n
.

Definition pair : nat -> Prop :=
  fun t => both (pending 59 t 0)
    (both (someN (fun u => both (lost 59 t u) (eqN (mulN 4 u) (mulN 3 (words t)))))
      (both (pending 78 t 4) (someN (fun v => both (lost 78 t v)
        (eqN (addN (mulN 12 v) 32) (mulN 11 (words t)))))))
.

Definition joint : nat -> nat -> Prop :=
  fun t z => someN (fun u => someN (fun v =>
    both (tested 59 t u) (both (tested 78 t v) (eqN (addN u v) z))))
.

Definition OriginalLaw : Prop :=
  allN (fun t => given (leN 2 t) (given (leN t 38) (
    pair t)))
.

Definition ExtendedLaw : Prop :=
  allN (fun t => given (leN 2 t) (given (leN t 41) (
    pair t)))
.

Definition OpeningLaw : Prop :=
  allN (fun b => allN (fun g => allN (fun w =>
    given (chosen b) (
    pays b 1 g w (addN (mulN 2 g) (mulN 2 w))))))
.

Definition SameLaw : Prop :=
  allN (fun b => allN (fun t => allN (fun i =>
    allN (fun j => given (chosen b) (given (leN t 41) (
    agrees b t i j))))))
.

Definition OddLaw : Prop :=
  allN (fun t => allN (fun g => allN (fun w =>
    given (leN 2 t) (
    someN (fun z => both (pays 59 t g w z) (eqN (mulN 4 z) (mulN 3 (mulN (words t) g))))))))
.

Definition EvenLaw : Prop :=
  allN (fun t => allN (fun g => allN (fun w =>
    given (leN 2 t) (given (leN t 41) (
    someN (fun z => both (pays 78 t g w z)
      (eqN (addN (mulN 12 z) (mulN 32 g)) (addN (mulN 11 (mulN (words t) g)) (mulN 48 w)))))))))
.

Definition UniqueLaw : Prop :=
  allN (fun b => allN (fun t => allN (fun g =>
    allN (fun w => allN (fun u => allN (fun v =>
    given (pays b t g w u) (given (pays b t g w v) (
    eqN u v))))))))
.

Definition TwoLaw : Prop :=
  allN (fun b => given (chosen b) (
    tested b 2 12))
.

Definition FinishedLaw : Prop :=
  allN (fun t => given (leN 2 t) (
    tested 59 t 12))
.

Definition MovingLaw : Prop :=
  allN (fun t => given (leN 2 t) (given (leN t 42) (
    tested 78 t (subN (mulN 16 t) 20))))
.

Definition BillLaw : Prop :=
  allN (fun t => given (leN 2 t) (given (leN t 42) (
    joint t (subN (mulN 16 t) 8))))
.

Definition UniqueWorkLaw : Prop :=
  allN (fun b => allN (fun t => allN (fun u =>
    allN (fun v => given (tested b t u) (given (tested b t v) (
    eqN u v))))))
.

Definition ConcreteLaw : Prop :=
  joint 41 648
.

Theorem original_law : OriginalLaw.
Proof.
  intros t L H. apply ReturnCounts.ten. unfold leN in *. lia.
Qed.

Theorem extended_law : ExtendedLaw.
Proof.
  intros t L H. apply ReturnCounts.ten. split;assumption.
Qed.

Theorem opening_law : OpeningLaw.
Proof.
  exact PrefixPrice.first_cost.
Qed.

Theorem same_law : SameLaw.
Proof.
  exact PrefixPrice.stable_ending.
Qed.

Theorem odd_law : OddLaw.
Proof.
  exact ReturnCounts.odd_case.
Qed.

Theorem even_law : EvenLaw.
Proof.
  intros t g w L H. apply ReturnCounts.even_case. split;assumption.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros b t g w u v x y. exact (Walk.bill_unique _ _ _ _ _ _ _ _ x y).
Qed.

Theorem two_law : TwoLaw.
Proof.
  exact PrefixPrice.two.
Qed.

Theorem finished_law : FinishedLaw.
Proof.
  exact PrefixPrice.stop_cost.
Qed.

Theorem moving_law : MovingLaw.
Proof.
  intros t L H. apply PrefixPrice.regular_cost. split;assumption.
Qed.

Theorem bill_law : BillLaw.
Proof.
  intros t L H. destruct (PrefixPrice.bill t (conj L H)) as [u [v [X [Y E]]]].
  exists u,v. split;[auto|]. split;[auto|]. unfold eqN,addN,subN,mulN. lia.
Qed.

Theorem unique_work_law : UniqueWorkLaw.
Proof.
  exact PrefixPrice.unique_work.
Qed.

Theorem concrete_law : ConcreteLaw.
Proof.
  exact (bill_law 41 ltac:(unfold leN;lia) ltac:(unfold leN;lia)).
Qed.
