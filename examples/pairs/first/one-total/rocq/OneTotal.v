From Stdlib Require Import Arith Bool.
Require CutMenus Counted CountSteps CountPrice Robust Eight.
Definition Row := CutMenus.Row.
Definition A := CutMenus.A.
Definition B := CutMenus.B.
Definition C := CutMenus.C.
Definition allN (p:nat->Prop) := forall x,p x.
Definition anyN (p:nat->Prop) := exists x,p x.
Definition allR (p:Row->Prop) := forall i,p i.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition deny (p:Prop) := ~p.
Definition iffP (p q:Prop) := p<->q.
Definition eqN (x y:nat) := x=y.
Definition diff (x y:nat) := x<>y.
Definition ltN (x y:nat) := x<y.
Definition leN (x y:nat) := x<=y.
Definition addN (x y:nat) := x+y.
Definition subN (x y:nat) := x-y.
Definition times (x y:nat) := x*y.
Definition modN (x y:nat) := x mod y.
Definition minN (x y:nat) := Nat.min x y.
Definition power (n:nat) := 2^n.
Definition prime := Robust.prime.
Definition picks := Counted.picks.
Definition available := Counted.available.
Definition hole := CutMenus.lo.
Definition seen (m:nat) (i:Row) (x:nat) := CutMenus.sees m 0 i 0 x.
Definition source := Counted.source.
Definition size e x := Counted.ones (e+2) x.
Definition close := CountSteps.close.
Definition wins := CountPrice.wins.
Definition commonMod := Eight.commonMod.
Definition samePrimes := Eight.samePrimes.
Definition sole := Eight.sole.

Definition top : nat -> nat :=
  fun e => addN (times 4 (power e)) 1
.

Definition mid : nat -> nat :=
  fun e => times 2 (power e)
.

Definition near : nat -> nat -> nat :=
  fun e t => minN t (subN (top e) t)
.

Definition inner : nat -> nat -> Prop :=
  fun e x => both (ltN (power e) x) (both (ltN x (mid e)) (eqN (modN x 8) 1))
.

Definition good : nat -> nat -> nat -> Prop :=
  fun e x r => either (both (eqN x (mid e)) (ltN (times 2 r) e))
    (both (eqN r 0) (inner e x))
.

Definition triple : nat -> nat -> nat -> nat -> nat -> Prop :=
  fun e t a b c => both (picks e A t a) (both (picks e B t b) (picks e C t c))
.

Definition present : nat -> nat -> Prop :=
  fun e t => both (available e A t) (both (available e B t) (available e C t))
.

Definition endPair : nat -> nat :=
  fun e => addN (mid e) 1
.

Definition plusEight : nat -> nat :=
  fun e => addN (mid e) 8
.

Definition OriginalLaw : Prop :=
  both (samePrimes 3 A B)
    (both (sole 3 A 17 15) (both (sole 3 B 17 16) (deny (available 3 C 17))))
.

Definition ActualLaw : Prop :=
  allN (fun e => allR (fun i => allN (fun x =>
    iffP (available e i x) (seen (power e) i x))))
.

Definition LowerLaw : Prop :=
  allN (fun e => allN (fun t => given (leN t (mid e)) (
    allR (fun i => allN (fun k =>
    iffP (picks e i t k) (both (diff t (hole (power e) i))
      (eqN k (size e (source (power e) i t)))))))))
.

Definition UpperLaw : Prop :=
  allN (fun e => allN (fun t => given (leN t (mid e)) (
    allR (fun i => allN (fun k =>
    iffP (picks e i (subN (top e) t) k) (both (diff t (hole (power e) i))
      (eqN k (subN (addN e 2) (size e (source (power e) i t))))))))))
.

Definition UniqueLaw : Prop :=
  allN (fun e => allR (fun i => allN (fun t =>
    allN (fun a => allN (fun b => given (picks e i t a) (
    given (picks e i t b) (
    eqN a b)))))))
.

Definition ErrorLaw : Prop :=
  allN (fun r => allN (fun a => allN (fun b =>
    iffP (close (times 2 r) a b)
      (anyN (fun y => both (close r a y) (close r b y))))))
.

Definition MirrorLaw : Prop :=
  allN (fun e => allN (fun t => given (leN t (top e)) (
    allN (fun r =>
    iffP (wins e t r) (wins e (subN (top e) t) r)))))
.

Definition LowLaw : Prop :=
  allN (fun e => allN (fun t => given (leN 2 e) (
    given (leN t (mid e)) (allN (fun r =>
    iffP (wins e t r) (good e t r))))))
.

Definition ExactLaw : Prop :=
  allN (fun e => allN (fun t => given (leN 2 e) (
    given (leN t (top e)) (allN (fun r =>
    iffP (wins e t r) (good e (near e t) r))))))
.

Definition SharedLaw : Prop :=
  allN (fun e => allN (fun t => given (leN 2 e) (
    given (leN t (top e)) (
    iffP (both (present e t) (wins e t 0)) (inner e (near e t))))))
.

Definition PrimeLaw : Prop :=
  allN (fun e => allN (fun t => allN (fun r =>
    given (leN 2 e) (given (leN t (top e)) (given (prime t) (
    iffP (wins e t r) (either (both (eqN t (endPair e)) (ltN (times 2 r) e))
      (both (eqN r 0) (inner e t)))))))))
.

Definition OptimumLaw : Prop :=
  allN (fun e => allN (fun r => given (leN 2 e) (
    iffP (anyN (fun t => both (leN t (top e)) (wins e t r))) (ltN (times 2 r) e))))
.

Definition PivotLaw : Prop :=
  allN (fun e => given (leN 2 e) (
    both (picks e A (endPair e) (addN e 1))
      (both (picks e B (endPair e) 1) (deny (available e C (endPair e))))))
.

Definition ParityLaw : Prop :=
  allN (fun e =>
    iffP (diff (modN (addN e 1) 2) (modN 1 2)) (eqN (modN e 2) 1))
.

Definition LowestLaw : Prop :=
  allN (fun e => given (leN 2 e) (
    triple e (addN (power e) 1) e 1 2))
.

Definition FixedLaw : Prop :=
  allN (fun e => given (leN 3 e) (
    both (leN (plusEight e) (top e)) (triple e (plusEight e) 2 4 3)))
.

Definition ResidueLaw : Prop :=
  allN (fun e => allN (fun q => given (leN 3 e) (
    given (ltN 0 q) (
    iffP (commonMod e q) (leN 3 q)))))
.

Theorem original_law : OriginalLaw.
Proof.
  exact Eight.seventeen.
Qed.

Theorem actual_law : ActualLaw.
Proof.
  exact Counted.actual.
Qed.

Theorem lower_law : LowerLaw.
Proof.
  exact Counted.lower_read.
Qed.

Theorem upper_law : UpperLaw.
Proof.
  exact Counted.upper_read.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  exact Robust.unique.
Qed.

Theorem error_law : ErrorLaw.
Proof.
  exact CountSteps.joint.
Qed.

Theorem mirror_law : MirrorLaw.
Proof.
  exact CountPrice.mirror.
Qed.

Theorem low_law : LowLaw.
Proof.
  exact CountPrice.low.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  exact CountPrice.exact_price.
Qed.

Theorem shared_law : SharedLaw.
Proof.
  exact Robust.at_least.
Qed.

Theorem prime_law : PrimeLaw.
Proof.
  exact Robust.prime_total.
Qed.

Theorem optimum_law : OptimumLaw.
Proof.
  exact Robust.price.
Qed.

Theorem pivot_law : PivotLaw.
Proof.
  exact Robust.pivot.
Qed.

Theorem parity_law : ParityLaw.
Proof.
  exact Eight.pivot_binary.
Qed.

Theorem lowest_law : LowestLaw.
Proof.
  exact Robust.first.
Qed.

Theorem fixed_law : FixedLaw.
Proof.
  intros e h. exact (conj (Eight.marker_fits e h) (Eight.marker_works e h)).
Qed.

Theorem residue_law : ResidueLaw.
Proof.
  exact Eight.minimal.
Qed.
