From Stdlib Require Import Arith PeanoNat ZArith List Lia.
Require Import EdgeCount OldAddress SameThree ReadShort RowTapes Offsets.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition Index := Z.
Definition allI (f : Index -> Prop) := forall i:Index,(0<=i)%Z -> f i.
Definition leI (a b:Index) := (a<=b)%Z.
Definition before (n:nat) (u:Index) := (Z.log2 (Z.of_nat n)<u)%Z.
Definition hit (n:nat) := OldAddress.warning n 16.
Definition early := EdgeCount.front.
Definition addresses := OldAddress.addresses.
Definition clean := EdgeCount.clean.
Definition tails := EdgeCount.tails.
Definition rules := SameThree.enough.
Definition cleanBudget := EdgeCount.saved.
Definition clear := Offsets.cleared.
Definition finalBudget := Offsets.settled.
Definition firstMatch d i := ReadShort.agrees RowTapes.raw14 (ReadShort.tag 0) d i.
Definition shortMatch d i := ReadShort.agrees RowTapes.raw11 (ReadShort.tag 1) d i.
Open Scope Z_scope.

Definition OriginalLaw : Prop :=
implies early (implies clean (allN (fun n => implies (before n 33554432)
  (iffP (hit n) (eqN n 33)))))
.

Definition CleanPriceLaw : Prop :=
allI (fun u => iffP (cleanBudget u) (leI u 33554434))
.

Definition TwoMoreLaw : Prop :=
implies early (implies clean (allN (fun n => implies (before n 33554434)
  (iffP (hit n) (eqN n 33)))))
.

Definition AddressLaw : Prop :=
allI (fun d => iffP (rules d) (leI 3 d))
.

Definition SuffixLaw : Prop :=
allI (fun d => iffP (clear d 8278) (leI 18 d))
.

Definition OffsetLaw : Prop :=
allI (fun stop => iffP (clear 18 stop) (leI stop 8278))
.

Definition OneShortLaw : Prop :=
shortMatch 17 3888
.

Definition EdgeLaw : Prop :=
firstMatch 7 8278
.

Definition ContinueLaw : Prop :=
allI (fun d => implies (leI 7 d) (firstMatch d 8278))
.

Definition FinalPriceLaw : Prop :=
allI (fun u => iffP (finalBudget u) (leI u 33555469))
.

Definition LongerLaw : Prop :=
implies addresses (implies clean (implies tails (allN (fun n =>
  implies (before n 33555469) (iffP (hit n) (eqN n 33))))))
.

Theorem original_law : OriginalLaw.
Proof.
  intros starts screen n lt. unfold before in lt.
  exact (EdgeCount.clean_warning starts screen n ltac:(lia)).
Qed.

Theorem clean_price_law : CleanPriceLaw.
Proof.
  intros u _. refine (eq_rect 33554434 (fun p=>iffP (cleanBudget u) (leI u p))
    (EdgeCount.clean_limit u) _ _). reflexivity.
Qed.

Theorem two_more_law : TwoMoreLaw.
Proof. exact EdgeCount.clean_warning. Qed.

Theorem address_law : AddressLaw.
Proof. exact SameThree.exact_price. Qed.

Theorem suffix_law : SuffixLaw.
Proof. exact Offsets.price. Qed.

Theorem offset_law : OffsetLaw.
Proof. intros t _. exact (Offsets.endpoint t). Qed.

Theorem one_short_law : OneShortLaw.
Proof.
  unfold OneShortLaw.
  refine (eq_rect 17 (fun d=>shortMatch d 3888) RowTapes.almost _ _). reflexivity.
Qed.

Theorem edge_law : EdgeLaw.
Proof.
  unfold EdgeLaw.
  refine (eq_rect 8278 (fun i=>firstMatch 7 i) RowTapes.fits _ _). reflexivity.
Qed.

Theorem continue_law : ContinueLaw.
Proof. intros d _. exact (Offsets.narrow d). Qed.

Theorem final_price_law : FinalPriceLaw.
Proof.
  intros u _. refine (eq_rect 33555469 (fun p=>iffP (finalBudget u) (leI u p))
     (Offsets.precise u) _ _). reflexivity.
Qed.

Theorem longer_law : LongerLaw.
Proof.
  intros a c d n.
  refine (eq_rect 33555469 (fun u=>implies (before n u) (iffP (hit n) (eqN n 33)))
    (EdgeCount.exact_warning a c d n) _ _). reflexivity.
Qed.
