From Stdlib Require Import Arith Bool ZArith.
Require Evaluation Images Remeasure Calibrated.
Require Import IntegerPanel.
Require DoubleGap.
Definition allN (p:nat->Prop) := forall x,p x.
Definition allB (p:bool->Prop) := forall x,p x.
Definition allF p (h:Evaluation.Frame p->Prop) := forall u,h u.
Definition allC (p:(nat->nat)->Prop) := forall c,p c.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition deny (p:Prop) := ~p.
Definition iffP (p q:Prop) := p<->q.
Definition eqN (x y:nat) := x=y.
Definition ltN (x y:nat) := x<y.
Definition leN (x y:nat) := x<=y.
Definition addN (x y:nat) := x+y.
Definition subN (x y:nat) := x-y.
Definition times (x y:nat) := x*y.
Definition minimum := Nat.min.
Definition power := Nat.pow.
Definition yes (x:bool) := x=true.
Definition onBit := true.
Definition pos := false.
Definition neg := true.
Definition magnitude := Remeasure.mag.
Definition absLast (down:bool) := Z.abs_nat (if down then (-17)%Z else 17%Z).
Definition invertible {p} (u:Evaluation.Frame p) := Images.twoUnit u.
Definition before {p} (u:Evaluation.Frame p) := Images.earlier u.
Definition aligned {p} (u:Evaluation.Frame p) := Images.positive u.
Definition moved {p} (u:Evaluation.Frame p) := Images.negative u.
Definition certified {p} (u:Evaluation.Frame p) := Calibrated.valid u.
Definition equalImage {p} (u:Evaluation.Frame p) := Remeasure.same u.
Definition enough {p} (u:Evaluation.Frame p) := Remeasure.possible u.
Definition tryPower {p} (u:Evaluation.Frame p) d c (down:bool) :=
  let R:=Evaluation.tgt p u in
  let x:=Evaluation.power R (Evaluation.num R p) d in
  Remeasure.raw u (d+1) d c (if down then Evaluation.neg R x else x) x.
Definition bitN := IntegerPanel.bit.
Definition exponent := IntegerPanel.exp.
Definition reading := IntegerPanel.score.
Definition contact := IntegerPanel.scalar.
Definition isFull := IntegerPanel.full.
Definition fits := Calibrated.admissible.
Definition gap := DoubleGap.image.
Definition sameGap := DoubleGap.same.
Definition modN := Nat.modulo.
Definition factor a := if Nat.eqb (a mod 2) 0 then 4 else 2.
Definition start n := pivot (fun _ _=>True) first n.
Definition thenAt x n := pivot (fun a b=>x=true -> first a b=0%Z) second n.
Definition endAt x y down n := pivot (allow x y) (last down) n.
Definition exampleOut (n:nat) :=
  (first (-612,-34,3) (2,0,0)=0 /\ second (-612,-34,3) (2,0,0)=0 /\
   last false (-612,-34,3) (2,0,0)=0 /\ last true (-612,-34,3) (2,0,0)= -Z.of_nat n)%Z.
Definition pairCost down n := pivot changed (fresh down) n.
Definition renewed j a b :=
  pivot changed freshMiddle j /\ pivot bothChanged (fresh false) a /\ pivot bothChanged (fresh true) b.
Definition newOut (a b:nat) :=
  (bothChanged (-18,-1,0) (1,0,0) /\ fresh false (-18,-1,0) (1,0,0)= -Z.of_nat a /\
   fresh true (-18,-1,0) (1,0,0)= -Z.of_nat b)%Z.

Definition depth : nat -> nat -> nat :=
  fun k s => subN (subN k 1) s
.

Definition num : bool -> bool -> nat :=
  fun x y => addN (bitN x) (bitN y)
.

Definition proper : bool -> bool -> bool -> Prop :=
  fun x y w => deny (both (yes x) (both (yes y) (yes w)))
.

Definition OriginalLaw : Prop :=
  both (eqN (addN 17 (minimum 2 (subN 2 1))) 18) (eqN (addN 17 2) 19)
.

Definition MarksLaw : Prop :=
  allB (fun f =>
    both (eqN (magnitude 17 1 1) 306) (both (eqN (magnitude 17 1 2) 595) (eqN (absLast f) 17)))
.

Definition EarlierLaw : Prop :=
  allN (fun p => allF p (fun u => allN (fun r =>
    allN (fun d =>
    before u r d r))))
.

Definition AlignedLaw : Prop :=
  allN (fun p => allF p (fun u => allN (fun r =>
    allN (fun d =>
    aligned u r d r))))
.

Definition MovedLaw : Prop :=
  allN (fun p => allF p (fun u => given (invertible u) (
    allN (fun r => allN (fun d =>
    moved u r d (minimum r d))))))
.

Definition BinaryLaw : Prop :=
  allF 2 (fun u => allN (fun r => allN (fun d =>
    moved u r d (minimum r (addN d 1)))))
.

Definition CalibratedLaw : Prop :=
  allN (fun p => allF p (fun u => given (invertible u) (
    allN (fun r => allN (fun d => given (leN r (addN d 1)) (
    certified u r d r (minimum r d)))))))
.

Definition StrictLaw : Prop :=
  allN (fun p => allF p (fun u => given (invertible u) (
    allN (fun d => allC (fun c =>
    both (deny (tryPower u d c pos)) (tryPower u d c neg))))))
.

Definition DepthLaw : Prop :=
  allN (fun p => allF p (fun u => given (invertible u) (
    allN (fun r => allN (fun d => given (leN r (addN d 1)) (
    allC (fun c =>
    iffP (equalImage u r d c) (leN r d))))))))
.

Definition ScaleLaw : Prop :=
  allN (fun k => allN (fun s => given (ltN s k) (
    allN (fun p => allN (fun a =>
    both (eqN (times (power p s) (magnitude p (depth k s) a)) (magnitude p (subN k 1) a))
      (eqN (times (power p s) (power p (depth k s))) (power p (subN k 1))))))))
.

Definition TradeLaw : Prop :=
  allN (fun p => allF p (fun u => given (invertible u) (
    allN (fun k => allN (fun s => given (ltN s k) (
    allN (fun b => allC (fun c =>
    iffP (enough u k b s c) (leN k (addN s b))))))))))
.

Definition ControlLaw : Prop :=
  allF 2 (fun u => allN (fun r => allN (fun d =>
    given (leN r (addN d 1)) (allC (fun c =>
    equalImage u r d c)))))
.

Definition NoPairLaw : Prop :=
  allF 2 (fun u => allN (fun k => allN (fun s =>
    allC (fun c =>
    deny (enough u k 1 s c)))))
.

Definition ProfilesLaw : Prop :=
  allF 17 (fun u => given (invertible u) (allB (fun x =>
    allB (fun y =>
    both (certified u 0 1 0 0) (both (certified u (bitN x) 1 (bitN x) (bitN x))
      (certified u (num x y) 1 (exponent x y pos) (exponent x y neg)))))))
.

Definition IntegerLaw : Prop :=
  allB (fun x => allB (fun y => allB (fun f =>
    both (start 0) (both (thenAt x (bitN x)) (endAt x y f (exponent x y f))))))
.

Definition WitnessLaw : Prop :=
  exampleOut 68
.

Definition CompleteLaw : Prop :=
  allB (fun x => allB (fun y => allB (fun w =>
    both (eqN (reading x y w pos) (contact x y w))
      (eqN (addN (reading x y w neg) (isFull x y w)) (contact x y w)))))
.

Definition ProperLaw : Prop :=
  allB (fun x => allB (fun y => allB (fun w =>
    iffP (eqN (reading x y w pos) (reading x y w neg)) (proper x y w))))
.

Definition ValuesLaw : Prop :=
  both (eqN (reading onBit onBit onBit pos) 19) (eqN (reading onBit onBit onBit neg) 18)
.

Definition BudgetLaw : Prop :=
  allN (fun z =>
    iffP (fits z) (either (eqN z 18) (eqN z 19)))
.

Definition DiameterLaw : Prop :=
  allN (fun a => allN (fun b => given (fits a) (
    given (fits b) (
    both (leN a (addN b 1)) (leN b (addN a 1))))))
.

Definition PairLaw : Prop :=
  both (pairCost pos 1) (pairCost neg 0)
.

Definition FurtherLaw : Prop :=
  both (renewed 1 1 0) (newOut 51 53)
.

Definition GapLaw : Prop :=
  allN (fun a => both (gap a pos 2) (gap a neg (factor a)))
.

Definition SpacingLaw : Prop :=
  allN (fun a => iffP (sameGap a) (eqN (modN a 2) 1))
.

Theorem gap_law : GapLaw.
Proof.
  intros a. exact (conj (DoubleGap.positive a) (DoubleGap.negative a)).
Qed.

Theorem spacing_law : SpacingLaw.
Proof.
  exact DoubleGap.agree.
Qed.

Theorem original_law : OriginalLaw.
Proof.
  split;reflexivity.
Qed.

Theorem marks_law : MarksLaw.
Proof.
  intros [];repeat split;reflexivity.
Qed.

Theorem earlier_law : EarlierLaw.
Proof.
  intros p u r d. exact (Images.previous u r d).
Qed.

Theorem aligned_law : AlignedLaw.
Proof.
  intros p u r d. exact (Images.positive_image u r d).
Qed.

Theorem moved_law : MovedLaw.
Proof.
  intros p u hu r d. exact (Images.negative_image u hu r d).
Qed.

Theorem binary_law : BinaryLaw.
Proof.
  exact Images.binary.
Qed.

Theorem calibrated_law : CalibratedLaw.
Proof.
  intros p u. exact (Calibrated.calibrated u).
Qed.

Theorem strict_law : StrictLaw.
Proof.
  intros p u. exact (Calibrated.strict u).
Qed.

Theorem depth_law : DepthLaw.
Proof.
  intros p u. exact (Remeasure.detect u).
Qed.

Theorem scale_law : ScaleLaw.
Proof.
  exact Remeasure.scale.
Qed.

Theorem trade_law : TradeLaw.
Proof.
  intros p u. exact (Remeasure.trade u).
Qed.

Theorem control_law : ControlLaw.
Proof.
  exact Remeasure.control.
Qed.

Theorem no_pair_law : NoPairLaw.
Proof.
  exact Remeasure.no_pair.
Qed.

Theorem profiles_law : ProfilesLaw.
Proof.
  exact Calibrated.profiles.
Qed.

Theorem integer_law : IntegerLaw.
Proof.
  intros x y f. exact (conj first_cost (conj (second_cost x) (last_cost x y f))).
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  exact IntegerPanel.actual.
Qed.

Theorem complete_law : CompleteLaw.
Proof.
  exact IntegerPanel.complete.
Qed.

Theorem proper_law : ProperLaw.
Proof.
  exact IntegerPanel.clash.
Qed.

Theorem values_law : ValuesLaw.
Proof.
  exact IntegerPanel.values.
Qed.

Theorem budget_law : BudgetLaw.
Proof.
  exact Calibrated.window.
Qed.

Theorem diameter_law : DiameterLaw.
Proof.
  exact Calibrated.envelope.
Qed.

Theorem pair_law : PairLaw.
Proof.
  exact IntegerPanel.rescaled.
Qed.

Theorem further_law : FurtherLaw.
Proof.
  exact (conj IntegerPanel.beyond IntegerPanel.after_numbers).
Qed.
