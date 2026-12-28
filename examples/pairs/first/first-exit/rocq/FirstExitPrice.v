From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require TopOnly RowScale RivalBound ShortPrice PolynomialRows Pinch Pressure SeventeenCosts ExactCut.
Definition Whole := Z.
Definition allN (p:nat->Prop) := forall x,p x.
Definition allI (p:Whole->Prop) := forall x,p x.
Definition someN (p:nat->Prop) := exists x,p x.
Definition given (a b:Prop) := a->b.
Definition deny (a:Prop) := ~a.
Definition iffP (a b:Prop) := a<->b.
Definition both (a b:Prop) := a /\ b.
Definition either (a b:Prop) := a \/ b.
Definition eqN (a b:nat) := a=b.
Definition leN (a b:nat) := a<=b.
Definition ltN (a b:nat) := a<b.
Definition neN (a b:nat) := a<>b.
Definition mulN (a b:nat) := a*b.
Definition next := S.
Definition addN (a b:nat) := a+b.
Definition pow2 := OddArithmetic.power.
Definition odd := TopOnly.odd.
Definition dv := Nat.divide.
Definition half (a:nat) := a/2.
Definition count := RowScale.ways.
Definition hit := RowScale.hit.
Definition common := RowScale.common.
Definition eqI (a b:Whole) := a=b.
Definition leI (a b:Whole) := (a<=b)%Z.
Definition ltI (a b:Whole) := (a<b)%Z.
Definition addI := Z.add.
Definition subI := Z.sub.
Definition mulI := Z.mul.
Definition modI := Z.modulo.
Definition dvI := Z.divide.
Definition up := Z.of_nat.
Definition bits := PolynomialRows.bits.
Definition low := Pinch.low.
Definition high := Pinch.high.
Definition partner := Pinch.partner.
Definition shuts := Pressure.shuts.
Definition cap512 := ExactCut.cap512.
Definition address := ExactCut.address.
Definition follows := ExactCut.follows.
Definition closeAt := ExactCut.closeAt.
Definition capped := SeventeenCosts.capped.
Definition factor := SeventeenCosts.factor.
Definition zeros := SeventeenCosts.zeros.
Definition big := 765765%Z.
Definition prev := 161793%Z.
Definition nextRow := 1210369%Z.
Definition largeStep := 2097152%Z.
Definition absurdity := False.

Definition middle : nat -> nat :=
  fun k => addN (mulN 2 k) 1
.

Definition paid : nat -> nat -> Prop :=
  fun k n => both (hit n k) (neN n (middle k))
.

Definition tight : nat -> nat -> Prop :=
  fun k n => dv (next n) (half (common k))
.

Definition lowPass : nat -> Prop :=
  fun d => allI (fun x => given (factor x) (deny (zeros x d)))
.

Definition highPass : nat -> Prop :=
  fun d => allI (fun x => given (capped x) (deny (zeros x d)))
.

Definition floor : nat -> nat -> Whole -> Whole -> Whole :=
  fun b s m a => mulI a (partner b s m a)
.

Definition after : nat -> nat -> Whole -> Whole -> Prop :=
  fun b s a t => both (leN s b) (both (both (leI (up 0) a) (ltI a (bits s)))
    (both (leI (up 0) t) (dvI (bits s) (subI t a))))
.

Definition total : Whole :=
  mulI (up 2) cap512
.

Definition panel : nat -> nat -> Prop :=
  fun n x => both (odd x) (both (eqN (next n) (mulN 512 x))
    (dvI (bits 764) (up (count n 1023))))
.

Definition EventLaw : Prop :=
  allN (fun k => allN (fun n =>
    iffP (hit n k) (both (ltN k n) (someN (fun j => eqN (count n k) (pow2 j))))))
.

Definition TwiceLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 5 k) (
    given (odd k) (given (paid k n) (
    dv (next n) (mulN (common k) 2))))))
.

Definition TopLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 5 k) (
    given (leN k 1023) (given (odd k) (given (paid k n) (
    tight k n))))))
.

Definition SearchLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 5 k) (
    given (leN k 1023) (given (odd k) (
    iffP (hit n k) (either (eqN n (middle k))
      (both (ltN (middle k) n) (both (tight k n)
        (someN (fun j => eqN (count n k) (pow2 j)))))))))))
.

Definition CutoffLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 5 k) (
    given (odd k) (given (paid k n) (given (deny (tight k n)) (
    leN 1025 k))))))
.

Definition PinchLaw : Prop :=
  allN (fun b => allN (fun s => allI (fun m =>
    allI (fun a => allI (fun t => allI (fun y =>
    given (after b s a t) (given (leI (up 0) y) (given (eqI m (mulI (addI (up 1) (mulI (bits b) t)) y)) (
    leI (floor b s m a) (high (addN b b) m))))))))))
.

Definition HeadLaw : Prop :=
  allN (fun b => allI (fun m => allI (fun z =>
    allI (fun y => given (ltI (up 0) z) (given (leI (up 0) y) (
    given (eqI m (mulI (addI (up 3) (mulI (bits b) z)) y)) (
    leI (low b m) (mulI (up 3) (high b m)))))))))
.

Definition GrowthLaw : Prop :=
  allN (fun b => allN (fun s => allN (fun u =>
    allI (fun m => allI (fun t => given (leN s u) (
    given (shuts b s m t) (
    shuts b u m t)))))))
.

Definition TinyLaw : Prop :=
  allN (fun s =>
    iffP (shuts 3 s (up 117) (up 3)) (leN 2 s))
.

Definition PinTwelveLaw : Prop :=
  allI (fun x => given (capped x) (given (zeros x 12) (
    eqI (modI x (up 256)) (up 1))))
.

Definition PinHighLaw : Prop :=
  allI (fun x => given (ltI (up 1) x) (given (eqI (modI x (up 2)) (up 1)) (
    given (zeros x 25) (
    eqI (modI x largeStep) nextRow))))
.

Definition SevenLaw : Prop :=
  allI (fun x => allI (fun y => given (ltI (up 1) x) (
    given (eqI (mulI x y) big) (given (eqI (modI x (up 256)) (up 1)) (
    absurdity)))))
.

Definition PricesLaw : Prop :=
  allN (fun d =>
    both (iffP (lowPass d) (leN 12 d)) (iffP (highPass d) (leN 25 d)))
.

Definition ControlsLaw : Prop :=
  both (both (factor (up 385)) (zeros (up 385) 11))
    (both (both (capped prev) (zeros prev 24)) (zeros nextRow 25))
.

Definition MultipleLaw : Prop :=
  eqI (mulI (up 512) cap512) (up (common 1023))
.

Definition StopsLaw : Prop :=
  both (deny (closeAt 252 address)) (closeAt 253 address)
.

Definition FinalPriceLaw : Prop :=
  allI (fun t => given (dvI (bits 253) (subI t address)) (allN (fun s =>
    iffP (closeAt s t) (leN 253 s))))
.

Definition AddressLaw : Prop :=
  allN (fun n => allN (fun x => given (panel n x) (
    follows (up x))))
.

Definition ImpossibleLaw : Prop :=
  allI (fun x => given (follows x) (
    deny (dvI x total)))
.

Theorem event_law : EventLaw.
Proof.
  intros. split;exact (fun h=>h).
Qed.

Theorem twice_law : TwiceLaw.
Proof.
  intros k n h o [p q]. exact (RivalBound.later k n h o p q).
Qed.

Theorem top_law : TopLaw.
Proof.
  intros k n h l o [p q]. exact (TopOnly.top k n h l o p q).
Qed.

Theorem search_law : SearchLaw.
Proof.
  exact TopOnly.classify.
Qed.

Theorem cutoff_law : CutoffLaw.
Proof.
  intros k n h o [p q] b. exact (TopOnly.cutoff k n h o p q b).
Qed.

Theorem pinch_law : PinchLaw.
Proof.
  intros b s m a t y [size [ran [tp r]]] yp eq. exact (Pinch.pinch b s m a t y size ran tp yp r eq).
Qed.

Theorem head_law : HeadLaw.
Proof.
  exact Pinch.head_bound.
Qed.

Theorem growth_law : GrowthLaw.
Proof.
  exact Pressure.persistent.
Qed.

Theorem tiny_law : TinyLaw.
Proof.
  exact Pressure.tiny.
Qed.

Theorem pin_twelve_law : PinTwelveLaw.
Proof.
  intros x [p [o _]] v. exact (SeventeenCosts.pin12 x p o v).
Qed.

Theorem pin_high_law : PinHighLaw.
Proof.
  exact SeventeenCosts.pin25.
Qed.

Theorem seven_law : SevenLaw.
Proof.
  intros x y p e r. exact (SeventeenCosts.seven x y p e r).
Qed.

Theorem prices_law : PricesLaw.
Proof.
  intro d. exact (conj (SeventeenCosts.factor_price d) (SeventeenCosts.size_price d)).
Qed.

Theorem controls_law : ControlsLaw.
Proof.
  split.
  - split;[split;[unfold up;lia|exists 1989%Z;reflexivity]|exact SeventeenCosts.last_factor].
  - split;[split;[unfold capped,SeventeenCosts.capped,prev;split;[lia|split;[reflexivity|lia]]|exact SeventeenCosts.last_cap]|exact SeventeenCosts.witness_cap].
Qed.

Theorem multiple_law : MultipleLaw.
Proof.
  exact ExactCut.cap_exact.
Qed.

Theorem stops_law : StopsLaw.
Proof.
  exact (conj ExactCut.last_low ExactCut.stop_now).
Qed.

Theorem final_price_law : FinalPriceLaw.
Proof.
  exact ExactCut.stop_price.
Qed.

Theorem address_law : AddressLaw.
Proof.
  intros n x [[u eq] [a d]].
  apply (ExactCut.receive n (Z.of_nat x));[|unfold eqN,next,mulN in a;lia|exact d].
  rewrite eq. replace (Z.of_nat (2*u+1)) with (1+Z.of_nat u*2)%Z by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Theorem impossible_law : ImpossibleLaw.
Proof.
  exact ExactCut.rejects.
Qed.
