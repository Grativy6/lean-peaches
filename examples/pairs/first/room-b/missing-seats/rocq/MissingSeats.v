From Stdlib Require Import Arith PeanoNat ZArith Lia List.
Require Import TwoKinds RateSteps CountGate AdmitMore.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition minusN (a b : nat) := a-b.
Definition nextN (a : nat) := S a.
Definition Index := Z.
Bind Scope Z_scope with Index.
Definition eqI (x y:Index) := x=y.
Definition gradeAt (x:Index) : Index := RateSteps.grade x.
Definition bill (k u:Index) : Index := RateSteps.cost k u.
Definition warned := CountGate.warning.
Definition hit := CountGate.hit.
Definition pass := AdmitMore.allowed.
Definition late := TwoKinds.late.
Definition uniformCost k c := RateSteps.uniform (Z.of_nat k) (Z.of_nat c).
Definition rateK k := Z.to_nat (RateSteps.grade (Z.of_nat k)).
Definition prior k r :=
  forall s:list nat, NoDup s -> (forall n, In n s -> (old k<=level n)%Z /\ hit n k) ->
    length s+r<=k.
Definition exact k b :=
  hit (2*k+1) k /\ account (fun n=>hit n k) b.
Definition upper := TwoKinds.ceiling.
Definition supply := TwoKinds.panel.
Definition evenK := TwoKinds.even.
Definition lines := AdmitMore.dataAt.
Definition countHere k b := small (pass k) b.
Definition together k b := TwoKinds.twoKinds k b (late k).
Definition whole k b := TwoKinds.twoKinds k b (fun _=>True).
Definition earlyK := TwoKinds.earlier.
Definition stripe := TwoKinds.prog.
Definition beforeK k := (head (Z.of_nat k) < old k)%Z.

Definition WarningLaw : Prop :=
allN (fun n => allN (fun k => iffP (warned n k) (hit n k)))
.

Definition TariffLaw : Prop :=
allN (fun k => implies (leN 16 k) (allN (fun c =>
  iffP (uniformCost k c) (leN (rateK k) c))))
.

Definition StepsLaw : Prop :=
both (eqI (gradeAt 19) 31) (both (eqI (gradeAt 20) 30)
 (both (eqI (gradeAt 30) 30) (both (eqI (gradeAt 31) 29)
 (both (eqI (gradeAt 63) 29) (both (eqI (gradeAt 64) 28)
 (both (eqI (gradeAt 33554431) 28) (eqI (gradeAt 33554432) 27)))))))
.

Definition FirstLaw : Prop :=
both (eqI (bill 16 5168) 79028) (eqI (bill 64 26684) 1493372)
.

Definition BeforeLaw : Prop :=
allN (fun k => implies (leN 16 k) (beforeK k))
.

Definition CatchLaw : Prop :=
allN (fun k => implies (leN 16 k) (allN (fun n =>
  implies (late k n) (implies (warned n k) (pass k n)))))
.

Definition CountLaw : Prop :=
allN (fun k => allN (fun b => implies (leN 16 k)
  (implies (lines k b) (countHere k b))))
.

Definition RowsLaw : Prop :=
allN (fun k => implies (leN 16 k) (implies (leN k 64)
  (implies (supply k) (exact k (upper k)))))
.

Definition PairLaw : Prop :=
allN (fun k => implies (leN 16 k) (implies (leN k 64)
  (implies (evenK k) (implies (supply k) (whole k (upper k))))))
.

Definition ShortLaw : Prop :=
both (eqN (upper 45) 1) (both (eqN (upper 46) 45) (eqN (upper 48) 49))
.

Definition OriginalLaw : Prop :=
allN (fun t => allN (fun k => implies (stripe k t)
  (implies (lines k (minusN k 4)) (prior k 4))))
.

Definition StripeLaw : Prop :=
allN (fun t => allN (fun k => implies (stripe k t)
  (implies (lines k (minusN k 4)) (together k (minusN k 4)))))
.

Definition GradeLaw : Prop :=
allN (fun t => allN (fun k => implies (stripe k t) (eqN (rateK k) 27)))
.

Definition EarlyLaw : Prop :=
allN (fun t => allN (fun k => implies (stripe k t)
  (implies (lines k (minusN k 4)) (implies (earlyK k)
    (whole k (nextN (minusN k 4)))))))
.

Theorem warning_law : WarningLaw.
Proof. exact CountGate.power_rule. Qed.

Theorem tariff_law : TariffLaw.
Proof.
  intros k p c. unfold iffP,uniformCost,leN,rateK. unfold leN in p.
  rewrite RateSteps.cost_iff by lia. pose proof (proj1 (RateSteps.rate (Z.of_nat k) ltac:(lia))). lia.
Qed.

Theorem steps_law : StepsLaw.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem first_law : FirstLaw.
Proof. vm_compute. split;reflexivity. Qed.

Theorem before_law : BeforeLaw.
Proof. exact TwoKinds.before. Qed.

Theorem catch_law : CatchLaw.
Proof.
  intros k p n r h. apply from31;[assumption|]. apply hit_paid;[assumption|assumption|].
  apply CountGate.power_rule;exact h.
Qed.

Theorem count_law : CountLaw.
Proof. exact AdmitMore.seating. Qed.

Theorem rows_law : RowsLaw.
Proof. exact TwoKinds.full. Qed.

Theorem pair_law : PairLaw.
Proof. exact TwoKinds.sheet. Qed.

Theorem short_law : ShortLaw.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem original_law : OriginalLaw.
Proof. intros t k p r. exact (TwoKinds.oldCap k t p r). Qed.

Theorem stripe_law : StripeLaw.
Proof.
  intros t k p r. pose proof (TwoKinds.large k t p). apply TwoKinds.combined;[lia|exact r].
Qed.

Theorem grade_law : GradeLaw.
Proof.
  intros t k p. pose proof (TwoKinds.large k t p).
  unfold eqN,rateK,grade. destruct (Z.ltb_spec (Z.of_nat k) 20);[lia|].
  destruct (Z.ltb_spec (Z.of_nat k) 31);[lia|]. destruct (Z.ltb_spec (Z.of_nat k) 64);[lia|].
  destruct (Z.ltb_spec (Z.of_nat k) 33554432);[lia|reflexivity].
Qed.

Theorem early_law : EarlyLaw.
Proof.
  intros t k p r e. pose proof (TwoKinds.large k t p).
  apply TwoKinds.whole;[lia|exact r|exact e].
Qed.
