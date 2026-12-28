From Stdlib Require Import ZArith Arith Lia.
Require FourQuestions NineLimits CloseLimits LocalSamples.
Open Scope nat_scope.
Definition allN (p:nat->Prop) := forall n,p n.
Definition allZ (p:Z->Prop) := forall z,p z.
Definition allF (p:(nat->nat)->Prop) := forall f,p f.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition given (p q:Prop) := p -> q.
Definition deny (p:Prop) := ~p.
Definition iffP (p q:Prop) := p <-> q.
Definition eqN (i j:nat) := i=j.
Definition leN (i j:nat) := i<=j.
Definition plus := Nat.add.
Definition times := Nat.mul.
Definition scaled (q:Z) (m e:nat) := (q=Z.of_nat m*2^Z.of_nat e)%Z.
Definition four := LocalSamples.f4.
Definition six := LocalSamples.f6.
Definition eight := LocalSamples.f8.
Definition warning := NineLimits.widthCost.
Definition power := NineLimits.full.
Definition listedHere := NineLimits.expected.
Definition tail := NineLimits.tailCase.
Definition gate := NineLimits.gate.
Definition hit := FourQuestions.hit.
Definition bottom := FourQuestions.low.
Definition raised := FourQuestions.up.
Definition key := FourQuestions.key.
Definition row := FourQuestions.row.
Definition limit := FourQuestions.limit.
Definition cheap := FourQuestions.enough.
Local Opaque NineLimits.widthCost NineLimits.full NineLimits.expected
  NineLimits.tailCase FourQuestions.hit FourQuestions.enough.

Definition PowerLaw : Prop :=
  allN (fun n => allN (fun k => iffP (warning n k) (power n k)))
.

Definition PriceLaw : Prop :=
  allN (fun d => both (iffP (gate 4 26 d) (leN 8 d))
    (both (iffP (gate 6 72 d) (leN 19 d)) (iffP (gate 8 101 d) (leN 18 d))))
.

Definition QuarticLaw : Prop :=
  allZ (fun z => allN (fun e => given (leN 29 e) (deny (scaled (four z) 3 e))))
.

Definition SexticLaw : Prop :=
  allZ (fun z => allN (fun e => given (leN 76 e) (deny (scaled (six z) 45 e))))
.

Definition OcticLaw : Prop :=
  allZ (fun z => allN (fun e => given (leN 108 e) (deny (scaled (eight z) 315 e))))
.

Definition TailLaw : Prop :=
  allN (fun n => allN (fun k => deny (tail n k)))
.

Definition WholeLaw : Prop :=
  allN (fun n => allN (fun k => given (leN k 9) (iffP (warning n k) (listedHere n k))))
.

Definition OriginalLaw : Prop :=
  allN (fun n => allN (fun k => given (leN 2 k) (given (leN k 9)
    (iffP (warning n k) (either (eqN n (plus (times 2 k) 1))
      (either (both (eqN k 2) (eqN n 90)) (both (eqN k 3) (eqN n 23))))))))
.

Definition ReadLaw : Prop :=
  allN (fun n => allN (fun k => given (hit n k) (both (eqN (key (bottom n)) k)
    (both (eqN (row (raised n)) n) (eqN (limit (raised n)) k)))))
.

Definition PairLaw : Prop :=
  both (hit 7 3) (both (hit 23 3) (both (deny (eqN 7 23)) (eqN (bottom 7) (bottom 23))))
.

Definition LowerLaw : Prop :=
  allN (fun i => allF (fun f => deny (cheap i f)))
.

Theorem power_law : PowerLaw.
Proof.
  exact NineLimits.power_law.
Qed.

Theorem price_law : PriceLaw.
Proof.
  exact NineLimits.price_law.
Qed.

Theorem quartic_law : QuarticLaw.
Proof.
  exact CloseLimits.high4.
Qed.

Theorem sextic_law : SexticLaw.
Proof.
  exact CloseLimits.high6.
Qed.

Theorem octic_law : OcticLaw.
Proof.
  exact CloseLimits.high8.
Qed.

Theorem tail_law : TailLaw.
Proof.
  exact CloseLimits.no_tail.
Qed.

Theorem whole_law : WholeLaw.
Proof.
  exact CloseLimits.full.
Qed.

Theorem original_law : OriginalLaw.
Proof.
  exact CloseLimits.original.
Qed.

Theorem read_law : ReadLaw.
Proof.
  exact FourQuestions.recover.
Qed.

Theorem pair_law : PairLaw.
Proof.
  exact FourQuestions.shorter.
Qed.

Theorem lower_law : LowerLaw.
Proof.
  exact FourQuestions.lower.
Qed.
