From Stdlib Require Import List ZArith Lia.
Require FourSites MarginBound.
Definition Whole := Z.
Definition Names := list nat.
Definition allN (p:nat->Prop) := forall i,p i.
Definition someN (p:nat->Prop) := exists i,p i.
Definition allL (p:Names->Prop) := forall xs,p xs.
Definition someL (p:Names->Prop) := exists xs,p xs.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition iffP (p q:Prop) := p <-> q.
Definition eqN (x y:nat) := x=y.
Definition leN (x y:nat) := x<=y.
Definition ltN (x y:nat) := x<y.
Definition mulN (x y:nat) := x*y.
Definition addN (x y:nat) := x+y.
Definition divN := Nat.div.
Definition bits (x:nat) := 2^x.
Definition nodup := @NoDup nat.
Definition containsN := @In nat.
Definition len := @length nat.
Definition reaches := FourSites.reaches.
Definition up := Z.of_nat.
Definition times := Z.mul.
Definition plusI := Z.add.
Definition minusI := Z.sub.
Definition eqI (a b:Whole) := a=b.
Definition leI := Z.le.
Definition ltI := Z.lt.
Open Scope Z_scope.

Definition period : Whole :=
  9671406556917033397649408
.

Definition mass : Whole :=
  598566371486443418719064
.

Definition numerator : Whole :=
  61890312227474923184
.

Definition denominator : Whole :=
  1000000000000000000000
.

Definition margin : Whole :=
  8185976273242389036924928
.

Definition minimum : Whole :=
  981793567502572060797448
.

Definition landmark : Whole :=
  1000000000000000000000000
.

Definition missing : nat -> Prop :=
  fun k => allN (fun d => allL (fun xs => given (nodup xs)
    (given (allN (fun r => given (containsN r xs) (reaches k d r)))
    (leN (addN (len xs) 2) k))))
.

Definition support : nat -> nat -> nat -> Prop :=
  fun a n z => someL (fun xs => both
    (both (nodup xs) (allN (fun k => given (containsN k xs)
      (both (both (leN a k) (ltN k (addN a n))) (missing k)))))
    (eqN (len xs) z))
.

Definition strict : nat -> nat -> Prop :=
  fun n z => ltI (times numerator (up n)) (times denominator (up z))
.

Definition credit : nat -> nat -> Whole -> Prop :=
  fun n z r => leI (times (up n) mass) (times period (plusI (up z) r))
.

Definition earns : nat -> Whole -> Prop :=
  fun n r => ltI (times (times period r) denominator) (times (up n) margin)
.

Definition answer : nat -> nat -> Prop :=
  fun a n => someN (fun z => both (support a n z) (strict n z))
.

Definition OriginalLaw : Prop :=
  allN (fun n => given (leN (bits 149) n) (
    answer 0 n))
.

Definition DensityLaw : Prop :=
  both (eqI period (up (bits 83)))
    (eqI (times mass denominator) (plusI (times period numerator) margin))
.

Definition WindowLaw : Prop :=
  allN (fun a => allN (fun n =>
    someN (fun z => both (support a n z)
      (both (leI (times (up (divN n (bits 83))) mass) (up z)) (credit n z 831)))))
.

Definition PeriodsLaw : Prop :=
  allN (fun a => allN (fun t =>
    someN (fun z => both (support a (mulN t (bits 83)) z) (leI (times (up t) mass) (up z)))))
.

Definition SufficientLaw : Prop :=
  allN (fun n => allN (fun z => given (credit n z 831) (
    given (earns n 831) (
    strict n z))))
.

Definition CrossingLaw : Prop :=
  allN (fun n =>
    iffP (earns n 831) (leI minimum (up n)))
.

Definition UniformLaw : Prop :=
  allN (fun a => allN (fun n => given (leI minimum (up n)) (
    answer a n)))
.

Definition RoundLaw : Prop :=
  allN (fun a => allN (fun n => given (leI landmark (up n)) (
    answer a n)))
.

Definition CheckLaw : Prop :=
  both (ltI minimum landmark) (ltI landmark (up (bits 80)))
.

(* Keep large natural powers symbolic until moved to binary integers. *)
Local Opaque Nat.pow.

Theorem original_law : OriginalLaw.
Proof.
  assert (L:forall k,FourSites.shortage k -> missing k) by (intros k t;exact t).
  assert (S0:forall a n z,MarginBound.support a n z -> support a n z).
  { intros a n z [xs [[D H] E]]. exists xs. split;[split;[exact D|]|exact E].
    intros k K. destruct (H k K) as [R Z0]. exact (conj R (L k Z0)). }
  assert (G:forall n z,MarginBound.victories n z -> strict n z) by (intros n z h;exact h).
  intros n N. destruct (MarginBound.ordinary n N) as [z [F V]].
  exists z. exact (conj (S0 0%nat n z F) (G n z V)).
Qed.

Theorem density_law : DensityLaw.
Proof.
  unfold DensityLaw,both,eqI,up,bits. rewrite Nat2Z.inj_pow. vm_compute;split;reflexivity.
Qed.

Theorem window_law : WindowLaw.
Proof.
  exact MarginBound.interval.
Qed.

Theorem periods_law : PeriodsLaw.
Proof.
  exact MarginBound.exact_multiple.
Qed.

Theorem sufficient_law : SufficientLaw.
Proof.
  intros n z. exact (MarginBound.sufficient n z 831).
Qed.

Theorem crossing_law : CrossingLaw.
Proof.
  exact MarginBound.charge_iff.
Qed.

Theorem uniform_law : UniformLaw.
Proof.
  exact MarginBound.from_bound.
Qed.

Theorem round_law : RoundLaw.
Proof.
  exact MarginBound.from_round_bound.
Qed.

Theorem check_law : CheckLaw.
Proof.
  unfold CheckLaw,both,ltI,up,bits. rewrite Nat2Z.inj_pow. vm_compute;split;easy.
Qed.
