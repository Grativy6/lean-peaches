From Stdlib Require Import Arith PeanoNat ZArith List Lia Bool.
Require Import Hundredths CountGate ClaimOnce ZeroLabels WhichBits Seats BothCaps.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition neN (a b : nat) := a <> b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition plusN (a b : nat) := a+b.
Definition timesN (a b : nat) := a*b.
Definition warned := CountGate.warning.
Definition full := CountGate.hit.
Definition hit := CountGate.hit.
Definition first := CountGate.strong.
Definition eligible := CountGate.qualifies.
Definition sameClass (x y:nat) := x mod 16=y mod 16.
Definition byCount k := BothCaps.account (fun n=>hit n k).
Definition combined := BothCaps.account BothCaps.bothKinds.
Definition rate c := Hundredths.uniformRate (Z.of_nat c).
Definition discounted u := Z.to_nat (Hundredths.need (Z.of_nat u)).
Definition names k m := WhichBits.separates k (Z.of_nat m).
Definition contains m core := WhichBits.keeps (Z.of_nat m) (Z.of_nat core).
Definition reads m x y := Z.land (Z.of_nat m) (low (Z.of_nat x))=Z.land (Z.of_nat m) (low (Z.of_nat y)).
Definition inputs16 := BothCaps.local16.
Definition inputs18 := BothCaps.local18.
Definition inputs20 := BothCaps.local20.
Definition tenth (u:nat) := u/10.

Definition WarningLaw : Prop :=
allN (fun n => allN (fun k => iffP (warned n k) (full n k)))
.

Definition ListLaw : Prop :=
implies inputs16 (implies inputs18 (implies inputs20
  (both (byCount 16 17) (both (byCount 18 19) (byCount 20 21)))))
.

Definition OriginalLaw : Prop :=
implies inputs16 (allN (fun x => allN (fun y => implies (first x)
  (implies (negP (hit x 16)) (implies (sameClass x y) (iffP (hit y 16) (eqN y 33)))))))
.

Definition MoreLaw : Prop :=
allN (fun x => implies (first x) (eligible x))
.

Definition CatchLaw : Prop :=
implies inputs16 (allN (fun x => implies (hit x 16) (implies (neN x 33) (eligible x))))
.

Definition SingleLaw : Prop :=
implies inputs16 (allN (fun x => allN (fun y => implies (eligible x)
  (implies (eligible y) (implies (sameClass x y) (eqN x y))))))
.

Definition ShutLaw : Prop :=
implies inputs16 (allN (fun x => allN (fun y => implies (eligible x)
  (implies (negP (hit x 16)) (implies (sameClass x y) (iffP (hit y 16) (eqN y 33)))))))
.

Definition TogetherLaw : Prop :=
implies inputs16 (combined 17)
.

Definition PriceLaw : Prop :=
allN (fun c => iffP (rate c) (leN 990 c))
.

Definition SavingLaw : Prop :=
allN (fun u => eqN (plusN (discounted u) (tenth u)) (timesN 10 u))
.

Definition EighteenLaw : Prop :=
allN (fun m => implies (ltN m 256) (iffP (names 18 m) (contains m 143)))
.

Definition TwentyLaw : Prop :=
allN (fun m => implies (ltN m 256) (iffP (names 20 m) (contains m 175)))
.

Definition ReadEighteenLaw : Prop :=
implies inputs18 (allN (fun x => allN (fun y => implies (hit x 18) (implies (hit y 18)
  (implies (neN x 37) (implies (neN y 37) (implies (reads 143 x y) (eqN x y))))))))
.

Definition ReadTwentyLaw : Prop :=
implies inputs20 (allN (fun x => allN (fun y => implies (hit x 20) (implies (hit y 20)
  (implies (neN x 41) (implies (neN y 41) (implies (reads 175 x y) (eqN x y))))))))
.

Theorem warning_law : WarningLaw.
Proof. exact CountGate.power_rule. Qed.

Theorem list_law : ListLaw.
Proof. exact BothCaps.bounds. Qed.

Theorem original_law : OriginalLaw.
Proof.
  intros [cal boxes] x y test no same.
  exact (ClaimOnce.closes cal boxes x y (CountGate.strong_paid x test) no same).
Qed.

Theorem more_law : MoreLaw.
Proof. exact CountGate.strong_paid. Qed.

Theorem catch_law : CatchLaw.
Proof. intros [cal boxes] x yes other. exact (CountGate.strong_paid x (CountGate.additional x cal yes other)). Qed.

Theorem single_law : SingleLaw.
Proof. intros [cal boxes]. exact (ClaimOnce.unique16 cal boxes). Qed.

Theorem shut_law : ShutLaw.
Proof. intros [cal boxes]. exact (ClaimOnce.closes cal boxes). Qed.

Theorem together_law : TogetherLaw.
Proof. exact BothCaps.remaining. Qed.

Theorem price_law : PriceLaw.
Proof.
  intro c. unfold iffP,rate,leN. rewrite Hundredths.sharp by lia. lia.
Qed.

Theorem saving_law : SavingLaw.
Proof.
  intro u. unfold eqN,plusN,timesN,discounted,tenth.
  apply Nat2Z.inj. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_div.
  pose proof (Hundredths.rates (Z.of_nat u)).
  change (Z.of_nat 10) with 10%Z. pose proof (Z.div_mod (Z.of_nat u) 10 ltac:(lia)).
  pose proof (Z.mod_pos_bound (Z.of_nat u) 10 ltac:(lia)). lia.
Qed.

Theorem eighteen_law : EighteenLaw.
Proof. intros m bound. unfold ltN in bound. exact (WhichBits.mask18 (Z.of_nat m) ltac:(lia)). Qed.

Theorem twenty_law : TwentyLaw.
Proof. intros m bound. unfold ltN in bound. exact (WhichBits.mask20 (Z.of_nat m) ltac:(lia)). Qed.

Theorem read_eighteen_law : ReadEighteenLaw.
Proof.
  intros data x y hx hy dx dy same.
  exact (Seats.identify 18 143 (BothCaps.limited18 data)
    ((proj2 (WhichBits.mask18 143 ltac:(lia))) eq_refl) x y hx hy dx dy same).
Qed.

Theorem read_twenty_law : ReadTwentyLaw.
Proof.
  intros data x y hx hy dx dy same.
  exact (Seats.identify 20 175 (BothCaps.limited20 data)
    ((proj2 (WhichBits.mask20 175 ltac:(lia))) eq_refl) x y hx hy dx dy same).
Qed.
