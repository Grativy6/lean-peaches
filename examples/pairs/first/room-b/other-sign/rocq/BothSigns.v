From Stdlib Require Import Arith PeanoNat ZArith List Lia Bool.
Require Import Rounding TwoSigns TwoDigits Schedule EndAt SignReport.
Open Scope nat_scope.

Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition nextN (a : nat) := S a.
Open Scope Z_scope.
Definition Num := Z.
Definition allI (P:Num->Prop) := forall x, P x.
Definition someI (P:Num->Prop) := exists x, P x.
Definition equal (a b:Num) := a=b.
Definition different (a b:Num) := a<>b.
Definition leI (a b:Num) := a<=b.
Definition side b := 0<=b<=1.
Definition aligned m y z := y+z=3*B m.
Definition choose := TwoSigns.select.
Definition onCounts (P:(Num->Num)->Prop) := forall count, loss_inputs count -> P count.
Definition firstZero k := discarded k mod 2=0.
Definition nextMatch k := discarded k mod 4=2*(previous k mod 2).
Definition guards := Guards.
Definition earlierReport := reported control earlier.
Definition finalReport := reported control revised.
Definition priorReport := prior control.
Definition fitsEarlier := admits control oldDepth.
Definition fitsSomeDepth m := exists d, 0<=d /\ correctAt control d /\ admits control d m.
Definition works := canPay control.

Definition OriginalPairLaw : Prop :=
onCounts (fun count => allI (fun m => allI (fun y => allI (fun z =>
  implies (leI 28 m) (implies (mirror m y) (implies (mirror m z)
    (implies (aligned m y z) (either (full count m y) (full count m z)))))))))
.

Definition ChosenLaw : Prop :=
onCounts (fun count => allI (fun m => allI (fun y => allI (fun z =>
  implies (leI 28 m) (implies (mirror m y) (implies (mirror m z)
    (implies (aligned m y z) (full count m (choose m y z)))))))))
.

Definition ExactlyTwoLaw : Prop :=
allI (fun m => implies (leI 28 m) (someI (fun y => someI (fun z =>
  both (different y z) (both (aligned m y z) (allI (fun x =>
    iffP (mirror m x) (either (equal x y) (equal x z)))))))))
.

Definition IdentityLaw : Prop :=
allI (fun m => allI (fun n => allI (fun y => allI (fun z => allI (fun b => allI (fun c =>
  implies (leI 28 m) (implies (leI 28 n) (implies (mirror m y) (implies (mirror n z)
    (implies (side b) (implies (side c) (implies (equal (address m y b) (address n z c))
      (both (equal m n) (both (equal y z) (equal b c)))))))))))))))
.

Definition ThreeLaw : Prop :=
allN (fun k => pays k 3)
.

Definition FourLaw : Prop :=
allN (fun k => iffP (pays (nextN k) 4) (firstZero k))
.

Definition FiveLaw : Prop :=
allN (fun k => iffP (pays (nextN k) 5) (nextMatch k))
.

Definition GuardLaw : Prop :=
implies guards (both (pays 23 4) (negP (pays 23 5)))
.

Definition EarlierLaw : Prop :=
implies earlierReport (onCounts (fun count => allI (fun m => allI (fun y =>
  implies (leI 28 m) (implies (leI m 12000000) (implies (mirror m y) (full count m y)))))))
.

Definition LongerLaw : Prop :=
implies guards (implies finalReport (onCounts (fun count => allI (fun m => allI (fun y =>
  implies (leI 28 m) (implies (leI m 12582825) (implies (mirror m y) (full count m y))))))))
.

Definition FormerLaw : Prop :=
implies priorReport (allI (fun m => implies (leI 64 m)
  (iffP (fitsEarlier m) (leI m 12582816))))
.

Definition LastLaw : Prop :=
implies guards (implies finalReport (allI (fun m => implies (leI 64 m)
  (iffP (fitsSomeDepth m) (leI m 12582825)))))
.

Definition PriceLaw : Prop :=
implies finalReport (allI (fun m => allI (fun budget => implies (leI 12000000 m)
  (iffP (works m budget) (both (leI 64 budget) (leI m 12582825))))))
.

Theorem original_pair_law : OriginalPairLaw.
Proof. intros c data m y z. exact (pair_full c m y z data). Qed.

Theorem chosen_law : ChosenLaw.
Proof. intros c data m y z. exact (named c m y z data). Qed.

Theorem exactly_two_law : ExactlyTwoLaw.
Proof. exact pair_data. Qed.

Theorem identity_law : IdentityLaw.
Proof. exact SignReport.unique. Qed.

Theorem three_law : ThreeLaw.
Proof. exact Rounding.three. Qed.

Theorem four_law : FourLaw.
Proof. exact Rounding.four. Qed.

Theorem five_law : FiveLaw.
Proof. exact Rounding.five. Qed.

Theorem guard_law : GuardLaw.
Proof.
  intros [low bits]. split.
  - apply (proj2 (Rounding.four 22)).
    rewrite <- (Z.mod_mod_divide (discarded 22) 4 2) by (exists 2;reflexivity).
    rewrite bits;reflexivity.
  - intros high. pose proof (proj1 (Rounding.five 22) high) as step.
    rewrite low,bits in step. discriminate.
Qed.

Theorem earlier_law : EarlierLaw.
Proof.
  intros bits c data m y late high test.
  destruct (scheduled _ _ _ _ control (proj1 checked_routes) bits) as [fits works].
  assert (price:correctAt control oldDepth).
  { eapply Z.divide_trans; [|exact (Rounding.three 23)].
    change (2^oldDepth|2^8388611). apply before;unfold oldDepth;lia. }
  apply (full_mixed m control oldDepth _ c y data late test ltac:(unfold oldDepth;lia)
      price fits). intros. apply works. unfold middle,leI in *;lia.
Qed.

Theorem longer_law : LongerLaw.
Proof.
  intros g bits c data m y late high yes.
  exact (both_widths c control m y data (proj1 (through_guards g)) bits (conj late high) yes).
Qed.

Theorem former_law : FormerLaw.
Proof. intros bits m. exact (former control m bits). Qed.

Theorem last_law : LastLaw.
Proof. intros g bits m. exact (last_possible control m bits (through_guards g)). Qed.

Theorem price_law : PriceLaw.
Proof. intros bits m budget. exact (exact_price control m budget bits). Qed.
