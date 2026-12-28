From Stdlib Require Import Arith Lia ZArith.
Require OddArithmetic RowScale ShortPrice MiddleRow HalfSpan RatioGap Reference Movable SmallBand SmallTest LightBudget FullBand.
Definition allN (p:nat->Prop) := forall n,p n.
Definition someN (p:nat->Prop) := exists n,p n.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition deny (p:Prop) := ~p.
Definition iffP (p q:Prop) := p<->q.
Definition eqN (a b:nat) := a=b.
Definition diff (a b:nat) := a<>b.
Definition leN (a b:nat) := a<=b.
Definition ltN (a b:nat) := a<b.
Definition addN (a b:nat) := a+b.
Definition subN (a b:nat) := a-b.
Definition times (a b:nat) := a*b.
Definition divides := Nat.divide.
Definition power := Nat.pow.
Definition cut := Nat.div.
Definition bigger := Nat.max.
Definition next := S.
Definition count := RowScale.ways.
Definition bin := RowScale.F.bin.
Definition span := HalfSpan.block.
Definition warning := FullBand.widthHit.
Definition visible := SmallBand.visible.
Definition safeCompare := Reference.quiet.
Definition tailValue (n k w u v:nat) :=
  (Z.of_nat (count n k) mod 2^Z.of_nat w=2^Z.of_nat u+2^Z.of_nat v)%Z.

Definition halfwayRow : nat -> nat :=
  fun k => addN (times 2 k) 1
.

Definition forward : nat -> nat -> nat :=
  fun a d => addN (times 2 a) d
.

Definition firstLine : nat -> nat :=
  fun k => addN (addN (times 3 k) 13) (cut (addN k 14) 18)
.

Definition extra : nat -> nat :=
  fun k => bigger (cut (addN k 14) 18) (cut (subN k 202) 14)
.

Definition endRow : nat -> nat :=
  fun k => addN (addN (times 3 k) 13) (extra k)
.

Definition isPower : nat -> Prop :=
  fun x => someN (fun b => eqN x (power 2 b))
.

Definition eventAt : nat -> nat -> Prop :=
  fun n k => both (ltN k n) (isPower (count n k))
.

Definition reads : nat -> Prop :=
  fun w => allN (fun k => allN (fun n => given (leN 2 k) (given (ltN k 958)
    (given (ltN (halfwayRow k) n) (given (leN n (firstLine k)) (visible w (count n k)))))))
.

Definition allowed : nat -> Prop :=
  fun c => allN (fun k => allN (fun n => given (leN 2 k)
    (given (leN (times 18 n) (addN (times 55 k) c)) (iffP (warning n k) (eqN n (halfwayRow k))))))
.

Definition affine : nat -> Prop :=
  fun b => allN (fun k => allN (fun n => given (leN 2 k)
    (given (leN n (addN (addN (times 3 k) b) (extra k))) (iffP (eventAt n k) (eqN n (halfwayRow k))))))
.

Definition PowerLaw : Prop :=
  allN (fun n => allN (fun k =>
    iffP (warning n k) (eventAt n k)))
.

Definition OriginalLaw : Prop :=
  allN (fun k => allN (fun n => given (ltN 0 k) (
    given (leN n (times 3 (next k))) (
    iffP (warning n k) (eqN n (halfwayRow k))))))
.

Definition HalfLaw : Prop :=
  allN (fun k => allN (fun d =>
    eqN (addN (times 2 (count (forward (next k) d) k)) (span (next k) d)) (power 2 (forward (next k) d))))
.

Definition DivisorLaw : Prop :=
  allN (fun n => allN (fun a => allN (fun e =>
    allN (fun t => given (both (ltN 0 a) (leN a n)) (given (ltN 0 t) (
    given (divides (power 2 e) (times (bin n a) t)) (
    leN (power 2 e) (times n t))))))))
.

Definition CommonLaw : Prop :=
  allN (fun t =>
    someN (fun b => both (ltN 0 b) (both
      (allN (fun i => given (leN i t) (divides (bin t i) b)))
      (leN (times (next t) b) (power 4 t)))))
.

Definition ObstructionLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun e =>
    given (ltN 0 a) (given (divides (power 2 e) (span a d)) (
    leN (power 2 e) (times (forward a d) (times (power 2 (next d)) (bin (addN a d) (cut d 2)))))))))
.

Definition CountLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun k =>
    given (eqN a (next k)) (given (eventAt (forward a d) k) (
    leN (count (forward a d) k) (times (forward a d) (times (power 2 d) (bin (addN a d) (cut d 2)))))))))
.

Definition ReachLaw : Prop :=
  allN (fun a => allN (fun u => given (leN (times 5 u) a) (
    leN (times (power 16 u) (bin (times 3 a) a)) (times (power 11 u) (bin (addN (times 3 a) u) a)))))
.

Definition CompareLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun u =>
    allN (fun k => given (eqN a (next k)) (given (leN (times 5 u) a) (
    given (leN d (addN a u)) (given (eventAt (forward a d) k) (
    leN (times (power 16 u) (bin (times 3 a) a))
      (times (times (times (times 16 a) (power 11 u)) (power 2 (addN a u)))
        (bin (forward a u) (cut d 2)))))))))))
.

Definition TiltLaw : Prop :=
  allN (fun a => allN (fun u => allN (fun t =>
    given (leN (times 2 t) (addN a u)) (
    leN (times (times (power (bin (forward a u) t) 2) (power 27 a)) (power 3 u))
      (times (power 256 a) (power 16 u))))))
.

Definition SeedLaw : Prop :=
  safeCompare 959 64
.

Definition GlideLaw : Prop :=
  allN (fun a => allN (fun i => given (leN (addN 959 (times 14 i)) a) (
    safeCompare a (addN 64 i))))
.

Definition BanLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun u =>
    allN (fun k => given (eqN a (next k)) (given (leN (times 5 u) a) (
    given (leN d (addN a u)) (given (safeCompare a u) (
    deny (eventAt (forward a d) k)))))))))
.

Definition LargeLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 958 k) (
    given (ltN (halfwayRow k) n) (given (leN n (endRow k)) (
    deny (eventAt n k))))))
.

Definition WitnessLaw : Prop :=
  tailValue 1239 503 30 29 18
.

Definition SmallLaw : Prop :=
  allN (fun w => given (ltN w 30) (
    deny (visible w (count 1239 503))))
.

Definition PrecisionLaw : Prop :=
  both (reads 30) (allN (fun w => given (reads w) (leN 30 w)))
.

Definition GeometryLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 2 k) (
    iffP (leN n (endRow k))
      (either (leN (times 18 n) (addN (times 55 k) 248)) (leN (addN (times 14 n) 20) (times 43 k))))))
.

Definition FullLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 2 k) (
    given (leN n (endRow k)) (
    iffP (warning n k) (eqN n (halfwayRow k))))))
.

Definition AllCountsLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 2 k) (
    given (leN n (endRow k)) (
    iffP (isPower (count n k)) (either (leN n k) (eqN n (halfwayRow k)))))))
.

Definition PriceLaw : Prop :=
  allN (fun b =>
    iffP (affine b) (leN b 13))
.

Definition SlopeLaw : Prop :=
  allN (fun c =>
    iffP (allowed c) (leN c 248))
.

Definition LaterLaw : Prop :=
  allN (fun k => allN (fun n => given (leN 2 k) (
    given (warning n k) (given (diff n (halfwayRow k)) (
    both (ltN (addN (times 55 k) 248) (times 18 n)) (ltN (times 43 k) (addN (times 14 n) 20)))))))
.

Definition ExamplesLaw : Prop :=
  both (warning 7 1) (warning 23 3)
.

Theorem power_law : PowerLaw.
Proof.
  exact FullBand.warning.
Qed.

Theorem original_law : OriginalLaw.
Proof.
  intros k n p u. unfold iffP,warning. rewrite FullBand.warning. apply FullBand.original; [exact p|rewrite Nat.add_1_r;exact u].
Qed.

Theorem half_law : HalfLaw.
Proof.
  exact HalfSpan.identity.
Qed.

Theorem divisor_law : DivisorLaw.
Proof.
  exact MiddleRow.remove_odd.
Qed.

Theorem common_law : CommonLaw.
Proof.
  intro t. destruct (MiddleRow.common_row t) as [b [p [h v]]].
  exists b. split; [assumption|]. split; [exact h|].
  unfold leN,times,next,power. unfold OddArithmetic.power in v.
  rewrite Nat.add_1_r,Nat.pow_mul_r in v. exact v.
Qed.

Theorem obstruction_law : ObstructionLaw.
Proof.
  intros a d e h v.
  pose proof (RatioGap.obstruction _ _ _ h v) as b. rewrite Nat.add_1_r in b. exact b.
Qed.

Theorem count_law : CountLaw.
Proof.
  exact RatioGap.count_bound.
Qed.

Theorem reach_law : ReachLaw.
Proof.
  exact RatioGap.rightward.
Qed.

Theorem compare_law : CompareLaw.
Proof.
  exact RatioGap.compare.
Qed.

Theorem tilt_law : TiltLaw.
Proof.
  exact RatioGap.tilt.
Qed.

Theorem seed_law : SeedLaw.
Proof.
  exact Reference.seed.
Qed.

Theorem glide_law : GlideLaw.
Proof.
  exact Movable.glide.
Qed.

Theorem ban_law : BanLaw.
Proof.
  exact Movable.barred.
Qed.

Theorem large_law : LargeLaw.
Proof.
  exact Movable.large.
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  exact LightBudget.reading.
Qed.

Theorem small_law : SmallLaw.
Proof.
  exact LightBudget.witness.
Qed.

Theorem precision_law : PrecisionLaw.
Proof.
  exact LightBudget.optimal.
Qed.

Theorem geometry_law : GeometryLaw.
Proof.
  exact FullBand.geometry.
Qed.

Theorem full_law : FullLaw.
Proof.
  exact FullBand.band.
Qed.

Theorem all_counts_law : AllCountsLaw.
Proof.
  exact FullBand.band_power.
Qed.

Theorem price_law : PriceLaw.
Proof.
  exact FullBand.price.
Qed.

Theorem slope_law : SlopeLaw.
Proof.
  exact FullBand.best_line.
Qed.

Theorem later_law : LaterLaw.
Proof.
  exact FullBand.later.
Qed.

Theorem examples_law : ExamplesLaw.
Proof.
  exact (conj (proj2 (FullBand.warning _ _) SmallTest.one_outlier) (proj2 (FullBand.warning _ _) SmallTest.first_outlier)).
Qed.
