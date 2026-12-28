From Stdlib Require Import PeanoNat Arith ZArith Lia List.
Require BlockPacket PacketShape RepeatedBits UniqueTicket SampleFloor DistinctTails.
Local Open Scope nat_scope.
Definition allN (p:nat->Prop) := forall i,p i.
Definition someN (p:nat->Prop) := exists i,p i.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition iffP (p q:Prop) := p <-> q.
Definition eqN (x y:nat) := x=y.
Definition neN (x y:nat) := x<>y.
Definition leN (x y:nat) := x<=y.
Definition ltN (x y:nat) := x<y.
Definition addN (x y:nat) := x+y.
Definition mulN (x y:nat) := x*y.
Definition subN (x y:nat) := x-y.
Definition divN (x y:nat) := x/y.
Definition remN (x y:nat) := x mod y.
Definition power (i:nat) := 2^i.
Definition logN := Nat.log2.
Definition divides := Nat.divide.
Definition negP (p:Prop) := ~p.
Definition full := BlockPacket.full.
Definition source := BlockPacket.supplied.
Definition countLe := UniqueTicket.count_le.
Definition pass := BlockPacket.test.
Definition joint := DistinctTails.joint.
Definition build := DistinctTails.build.
Definition several := DistinctTails.several.
Definition band := BlockPacket.lengthAt.
Local Opaque BlockPacket.exact BlockPacket.full BlockPacket.supplied BlockPacket.test
  DistinctTails.joint DistinctTails.several UniqueTicket.count_le.

Definition reach : nat -> nat -> nat :=
  fun m q => power (addN (subN m q) 1)
.

Definition spacing : nat -> nat -> nat -> Prop :=
  fun r s z => both (leN (addN (addN s 2) (mulN 2 r)) z)
    (ltN (addN (power s) (mulN 2 r)) (addN z s))
.

Definition possible : nat -> nat -> nat -> nat -> nat -> Prop :=
  fun m q r s z => both (leN (addN q (mulN 2 r)) s)
    (both (spacing r s z) (leN z (logN m)))
.

Definition TwinsLaw : Prop :=
  allN (fun m => allN (fun t => given (leN 28 m) (
    given (leN t (band m (logN m))) (given (source m (logN m)) (
    full m t)))))
.

Definition SecondLaw : Prop :=
  allN (fun m => given (leN 28 m) (given (source m (logN m)) (
    countLe m (logN m) (power (addN (logN m) 1)))))
.

Definition DigitLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun t =>
    allN (fun r => given (leN 28 m) (given (leN 2 q) (
    given (leN q (logN m)) (given (leN t (reach m q)) (given (source m q) (
    given (divides (power r) t) (given (negP (full m t)) (
    someN (fun s => pass m q r t s))))))))))))
.

Definition MultiplesLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun t =>
    allN (fun r => given (leN 28 m) (given (leN 2 q) (
    given (leN q (logN m)) (given (leN t (reach m q)) (given (source m q) (
    given (divides (power r) t) (given (ltN (logN m) (addN q (mulN 2 r))) (
    full m t)))))))))))
.

Definition SmallLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun t =>
    given (leN 28 m) (given (leN 2 q) (given (leN q (logN m)) (
    given (leN t (reach m q)) (given (source m q) (given (leN t (power (power q))) (
    full m t)))))))))
.

Definition FirstWidthsLaw : Prop :=
  allN (fun m => allN (fun t => given (leN 28 m) (
    given (ltN m (addN (power (logN m)) (logN m))) (given (source m (logN m)) (given (leN t (reach m (logN m))) (
    full m t))))))
.

Definition FloorLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun r =>
    allN (fun t => allN (fun s => given (pass m q r t s) (
    ltN (power (addN (subN m (logN m)) (mulN 2 r))) t))))))
.

Definition LongerLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun t =>
    allN (fun r => given (leN 28 m) (given (leN 2 q) (
    given (leN q (logN m)) (given (leN t (reach m q)) (given (source m q) (
    given (divides (power r) t) (given (leN t (power (addN (subN m (logN m)) (mulN 2 r)))) (
    full m t)))))))))))
.

Definition SpacingLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun r =>
    allN (fun s => allN (fun z => given (leN 28 m) (
    given (leN 2 q) (
    iffP (someN (fun t => joint m q r t s z)) (possible m q r s z))))))))
.

Definition AttainLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun r =>
    allN (fun s => allN (fun z => given (leN 28 m) (
    given (leN 2 q) (given (possible m q r s z) (
    joint m q r (build m r s z) s z))))))))
.

Definition CapacityLaw : Prop :=
  allN (fun m => allN (fun q => allN (fun r =>
    given (leN 28 m) (given (leN 2 q) (
    iffP (several m q r) (both (leN (addN (addN q (mulN 4 r)) 2) (logN m))
      (ltN (power (addN q (mulN 2 r))) (addN (logN m) q))))))))
.

Definition EvenLaw : Prop :=
  allN (fun m => given (leN 28 m) (
    iffP (several m 2 1) (leN (power 15) m)))
.

Theorem twins_law : TwinsLaw.
Proof.
  intros m t late fit analytic. exact (PacketShape.both m t late analytic fit).
Qed.

Theorem second_law : SecondLaw.
Proof.
  exact UniqueTicket.all_second.
Qed.

Theorem digit_law : DigitLaw.
Proof.
  intros m q t r late lo hi fit input bits loss.
  exact (RepeatedBits.digit_test _ _ _ _ late lo hi fit bits input loss).
Qed.

Theorem multiples_law : MultiplesLaw.
Proof.
  intros m q t r late lo hi fit input bits short.
  exact (RepeatedBits.budget _ _ _ _ late lo hi fit bits input short).
Qed.

Theorem small_law : SmallLaw.
Proof.
  intros m q t late lo hi fit input bound.
  exact (SampleFloor.cover m q t lo fit bound input).
Qed.

Theorem first_widths_law : FirstWidthsLaw.
Proof.
  intros m t late bound input fit. exact (SampleFloor.band m late bound input t fit).
Qed.

Theorem floor_law : FloorLaw.
Proof.
  exact DistinctTails.start_at.
Qed.

Theorem longer_law : LongerLaw.
Proof.
  intros m q t r late lo hi fit input bits cap.
  exact (DistinctTails.longer m q t r late lo hi fit bits input cap).
Qed.

Theorem spacing_law : SpacingLaw.
Proof.
  exact DistinctTails.sharp.
Qed.

Theorem attain_law : AttainLaw.
Proof.
  intros m q r s z late lo [a [b c]]. exact (DistinctTails.make m q r s z late lo a b c).
Qed.

Theorem capacity_law : CapacityLaw.
Proof.
  exact DistinctTails.first_two.
Qed.

Theorem even_law : EvenLaw.
Proof.
  exact DistinctTails.even_cut.
Qed.
