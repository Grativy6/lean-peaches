From Stdlib Require Import List.
Require Import Keep TwoBooks Directory.

Definition allN (f : nat -> Prop) := forall n, f n.
Definition allBooks (f : Plan -> Prop) := forall c, f c.
Definition anyBook (f : Plan -> Prop) := exists c, f c.
Definition given (p q : Prop) := p -> q.
Definition both (p q : Prop) := p /\ q.
Definition iffP (p q : Prop) := p <-> q.
Definition denied (p : Prop) := ~ p.
Definition same (i j : nat) := i = j.
Definition member (i : nat) (xs : list nat) := In i xs.
Definition atLeastSeven (n : nat) := 7 <= n.
Definition zero := 0.
Definition two := 2.
Definition four := 4.
Definition eight := 8.
Definition thirtyFour := 34.
Definition ForcedLaw : Prop :=
allBooks (fun a => allBooks (fun b =>
  given (Via eight a) (given (Via thirtyFour b) (Dispute catalog a b zero two))))
.

Definition SingletonLaw : Prop :=
allN (fun u => allN (fun v =>
  iffP (anyBook (fun a => anyBook (fun b =>
    both (Via eight a) (both (Via thirtyFour b)
      (allN (fun k => allN (fun t =>
        iffP (Dispute catalog a b k t) (both (same k u) (same t v)))))))))
  (both (same u zero) (same v two))))
.

Definition OwnersLaw : Prop :=
allBooks (fun a => allBooks (fun b =>
  given (Via eight a) (given (Via thirtyFour b)
    (given (allN (fun k => allN (fun t =>
      given (Dispute catalog a b k t) (both (same k zero) (same t two)))))
      (both (PriceHit a thirtyFour) (PriceHit b eight))))))
.

Definition SevenLaw : Prop :=
allN (fun i => iffP (Possible i) (member i seven))
.

Definition WidthLaw : Prop :=
allN (fun k => iffP (Carries k) (atLeastSeven k))
.

Definition ThreeBitsLaw : Prop :=
both (Carries eight) (denied (Carries four))
.

Theorem forcedLaw : ForcedLaw.
Proof. exact (fixedSlip catalog registerOK). Qed.
Theorem singletonLaw : SingletonLaw.
Proof. exact sharedExact. Qed.
Theorem ownersLaw : OwnersLaw.
Proof. exact loneOwner. Qed.
Theorem sevenLaw : SevenLaw.
Proof. exact alternatives. Qed.
Theorem widthLaw : WidthLaw.
Proof. exact numberOfCodes. Qed.
Theorem threeBitsLaw : ThreeBitsLaw.
Proof. exact width. Qed.
