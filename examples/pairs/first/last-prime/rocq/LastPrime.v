From Stdlib Require Import List Arith ZArith.
Require DeeperRows RowScale PolynomialRows LastTurns CutoffSteps NineteenLeft
  JoinPrefix OddPositions Ends16 RecordTest OptimalRow WidthPrice FullWidth.
Local Open Scope nat_scope.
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
Definition either (p q:Prop) := p \/ q.
Definition neN (x y:nat) := x<>y.
Definition addN (x y:nat) := x+y.
Definition mulN (x y:nat) := x*y.
Definition power (k:nat) := 2^k.
Definition len := @length nat.
Definition nodup := @NoDup nat.
Definition containsN := @In nat.
Definition rangeN := seq 0.
Definition nilN := @nil nat.
Definition consN := @cons nat.
Definition negP (p:Prop) := ~p.
Definition remN := Nat.modulo.
Definition prime := DeeperRows.prime.
Definition divides := Nat.divide.
Definition period := RowScale.common.
Definition count (n:nat) := RowScale.ways n 16.
Definition pascal (n:nat) := RowScale.ways n 16.
Definition Wide := Z.
Definition eqW (u v:Wide) := u=v.
Definition ltW := Z.lt.
Definition addW := Z.add.
Definition modW := Z.modulo.
Definition dividesW := Z.divide.
Definition bits := PolynomialRows.bits.
Definition wideCount := Ends16.value.
Definition subN := Nat.sub.
Definition whole := Z.to_nat.
Definition atRow := WidthPrice.atRow.
Definition best := WidthPrice.best.
Definition samples := map atRow WidthPrice.samples.
Definition howMany (q:nat) := length (filter JoinPrefix.isPrime (seq 17 (q-16))).

Definition passes : nat -> nat -> nat -> Prop :=
  fun q n b => allN (fun p => given (prime p) (given (ltN 16 p) (given (leN p q)
    (eqN (remN (count n) p) (remN (power b) p)))))
.

Definition old : nat -> Prop :=
  fun a => either (leN a 16) (eqN a 32)
.

Definition forced : nat -> nat -> Prop :=
  fun q k => allN (fun n => allN (fun b =>
    given (passes q n b) (old (remN b (period k)))))
.

Definition reaches : nat -> nat -> nat -> Prop :=
  fun q k a => someN (fun n => someN (fun b =>
    both (passes q n b) (eqN (remN b (period k)) a)))
.

Definition ends : nat -> Prop :=
  fun k => both (leN 71 k) (leN k 82)
.

Definition cutoff : nat :=
  whole 11503
.

Definition prior : nat :=
  whole 11502
.

Definition exception : nat -> nat :=
  fun k => remN (whole 37002008445610036842837247278254416) (period k)
.

Definition picked : nat :=
  whole 71270956347639663183344833735945298490015588005028887247722737190794347750096912
.

Definition target : Wide :=
  bits 4200
.

Definition roof : nat -> Wide :=
  fun h => addW target (bits (subN 4200 h))
.

Definition wrong : nat -> nat -> nat -> nat -> Prop :=
  fun q n h d => both (passes q n 4200) (both (ltN 16 n) (both (leN h 4200)
    (both (ltW target (wideCount n)) (both (ltW (wideCount n) (roof h))
      (eqW (modW (wideCount n) (bits d)) (modW target (bits d)))))))
.

Definition everySplit : nat -> nat -> Prop :=
  fun q w => allN (fun h => allN (fun d => given (leN (addN h d) w)
    (someN (fun n => wrong q n h d))))
.

Definition low : nat -> nat -> Prop :=
  fun n d => both (passes 82 n 4200)
    (both (ltW target (wideCount n)) (dividesW (bits d) (wideCount n)))
.

Definition reads : nat -> nat -> nat -> Prop :=
  fun n h d => both (low n d) (both (leN h 4200) (ltW (wideCount n) (roof h)))
.

Definition yesAt : nat -> nat -> Prop :=
  fun h d => someN (fun n => reads n h d)
.

Definition serves : Names -> Prop :=
  fun xs => allN (fun d => given (leN d 166)
    (someN (fun n => both (containsN n xs) (reads n (subN 166 d) d))))
.

Definition countFrom : nat -> Prop :=
  fun q => allN (fun n => allN (fun b => given
    (allN (fun p => given (prime p) (given (ltN 16 p) (given (leN p q)
      (eqN (remN (pascal n) p) (remN (power b) p)))))) (old (remN b (period 71)))))
.

Definition OriginalLaw : Prop :=
  everySplit 82 166
.

Definition PrimePriceLaw : Prop :=
  allN (fun q =>
    iffP (everySplit q 166) (ltN q 83))
.

Definition SeventeenthLaw : Prop :=
  both (eqN (howMany 82) 16) (eqN (howMany 83) 17)
.

Definition ImpossibleLaw : Prop :=
  allN (fun n =>
    neN (remN (count n) 83) (remN (power 4200) 83))
.

Definition FixedRowLaw : Prop :=
  allN (fun d => given (leN d 166) (
    iffP (reads picked (subN 166 d) d) (both (leN 76 d) (leN d 84))))
.

Definition BudgetLaw : Prop :=
  allN (fun w =>
    iffP (everySplit 82 w) (leN w 184))
.

Definition TwoGapsLaw : Prop :=
  allN (fun d => given (leN d 185) (
    iffP (negP (yesAt (subN 185 d) d)) (either (eqN d 21) (eqN d 117))))
.

Definition NearestLaw : Prop :=
  allN (fun d => given (leN d 184) (
    both (reads (atRow d) (best d) d)
    (both (allN (fun n => given (low n d) (leN (atRow d) n)))
      (allN (fun h => iffP (yesAt h d) (leN h (best d)))))))
.

Definition SpanLaw : Prop :=
  allN (fun n => allN (fun i => allN (fun j =>
    given (leN i 166) (given (leN j 166) (given (reads n (subN 166 i) i) (
    given (reads n (subN 166 j) j) (
    leN j (addN i 32))))))))
.

Definition LongestLaw : Prop :=
  allN (fun d => given (leN 72 d) (given (leN d 104) (
    reads (atRow 104) (subN 166 d) d)))
.

Definition EightLaw : Prop :=
  both (eqN (len samples) 8) (serves samples)
.

Definition CoverLaw : Prop :=
  allN (fun k =>
    iffP (someL (fun xs => both (serves xs) (leN (len xs) k))) (leN 8 k))
.

Definition ExplicitLaw : Prop :=
  allN (fun q =>
    iffP (countFrom q) (leN cutoff q))
.

Definition PriceLaw : Prop :=
  allN (fun k => allN (fun q => given (ends k) (
    iffP (forced q k) (leN cutoff q))))
.

Definition DifferentLaw : Prop :=
  allN (fun k => given (ends k) (
    negP (old (exception k))))
.

Definition NineteenLaw : Prop :=
  allN (fun k => allN (fun r => given (ends k) (
    iffP (reaches prior k r) (either (old r) (eqN r (exception k))))))
.

Definition EighteenLaw : Prop :=
  allN (fun k => allN (fun r => given (ends k) (
    iffP (reaches cutoff k r) (old r))))
.

Local Opaque Nat.pow Z.pow Z.to_nat Nat.sub PolynomialRows.bits RowScale.common RowScale.ways.

Theorem original_law : OriginalLaw.
Proof.
  exact (proj2 (FullWidth.sharp_all 166) ltac:(apply Nat.leb_le;reflexivity)).
Qed.

Theorem prime_price_law : PrimePriceLaw.
Proof.
  exact FullWidth.price_at.
Qed.

Theorem seventeenth_law : SeventeenthLaw.
Proof.
  vm_compute;split;reflexivity.
Qed.

Theorem impossible_law : ImpossibleLaw.
Proof.
  exact FullWidth.impossible.
Qed.

Theorem fixed_row_law : FixedRowLaw.
Proof.
  exact FullWidth.one_sample.
Qed.

Theorem budget_law : BudgetLaw.
Proof.
  exact FullWidth.sharp_all.
Qed.

Theorem two_gaps_law : TwoGapsLaw.
Proof.
  exact FullWidth.fails_at.
Qed.

Theorem nearest_law : NearestLaw.
Proof.
  exact WidthPrice.quote_row.
Qed.

Theorem span_law : SpanLaw.
Proof.
  exact FullWidth.range_one.
Qed.

Theorem longest_law : LongestLaw.
Proof.
  exact FullWidth.thirty_three.
Qed.

Theorem eight_law : EightLaw.
Proof.
  exact (conj eq_refl WidthPrice.eight_work).
Qed.

Theorem cover_law : CoverLaw.
Proof.
  exact WidthPrice.cover_price.
Qed.

Theorem explicit_law : ExplicitLaw.
Proof.
  intro q;exact (NineteenLeft.price 71 q (conj (Nat.le_refl 71) (proj1 (Nat.leb_le 71 82) eq_refl))).
Qed.

Theorem price_law : PriceLaw.
Proof.
  exact NineteenLeft.price.
Qed.

Theorem different_law : DifferentLaw.
Proof.
  exact NineteenLeft.excluded.
Qed.

Theorem nineteen_law : NineteenLaw.
Proof.
  exact NineteenLeft.nineteen.
Qed.

Theorem eighteen_law : EighteenLaw.
Proof.
  exact NineteenLeft.eighteen.
Qed.
