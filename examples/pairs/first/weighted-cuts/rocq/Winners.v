From Stdlib Require Import Arith List.
Require Covers16 CutBounds Delivery16 Pieces16 Good16 All16 Once16 Roster16
    Rates16 Cheap16 Ties16 AtMost16 Eight16 Lone16 Winning16 Joint16 Whole16.
Definition Questions := list nat.
Definition Fees := nat->nat.
Definition allN (f:nat->Prop) := forall n,f n.
Definition allF (f:Fees->Prop) := forall p,f p.
Definition allQ (f:Questions->Prop) := forall xs,f xs.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition deny (p:Prop) := ~p.
Definition iffP (p q:Prop) := p<->q.
Definition eqN (x y:nat) := x=y.
Definition leN (x y:nat) := x<=y.
Definition lengthQ (xs:Questions) := length xs.
Definition scheduled xs := In xs Rates16.pure.
Definition numberQ := length Rates16.pure.
Definition fee := Covers16.bill.
Definition filled := Delivery16.decodes.
Definition wins := Covers16.wins.
Definition short := Rates16.small.
Definition listed := Pieces16.listed.
Definition exactCount := Once16.exactCount.
Definition order := Rates16.lowerBound.
Definition pureBound := Rates16.pureFloor.
Definition regular := Pieces16.regular.
Definition pieces := Pieces16.pieces.
Definition paid := Cheap16.paid.
Definition distinct := Rates16.distinct.
Definition winner := Rates16.winner.
Definition atMost := AtMost16.atMost.
Definition rate := Eight16.rate.
Definition offered := Eight16.offered.
Definition ranked := Lone16.possible.
Definition represented := Lone16.sameKey.
Definition compatible := Joint16.compatible.
Definition raised := Whole16.raised.
Definition totalWin := Whole16.whole.
Definition survives := Whole16.survives.
Definition target := Whole16.target.

Definition ThresholdLaw : Prop :=
  allQ (fun xs => iffP (filled xs) (wins xs))
.

Definition MinimumLaw : Prop :=
  allQ (fun xs => given (wins xs) (leN 16 (lengthQ xs)))
.

Definition CatalogueLaw : Prop :=
  allQ (fun xs => iffP (listed xs) (short xs))
.

Definition CensusLaw : Prop :=
  exactCount short 1949
.

Definition PoolLaw : Prop :=
  both (eqN numberQ 61) (allQ (fun xs => given (scheduled xs) (short xs)))
.

Definition PriceLaw : Prop :=
  allF (fun p => allN (fun v => iffP (order p v) (pureBound p v)))
.

Definition AverageLaw : Prop :=
  allF (fun p => allN (fun v => allN (fun i => allN (fun j => allN (fun k =>
    allQ (fun zs => given (regular i j k zs) (given (order p v)
      (iffP (eqN (fee p (pieces i j k zs)) v) (paid p v i j k zs)))))))))
.

Definition UpperLaw : Prop :=
  allF (fun p => allN (fun v => given (distinct p) (atMost (winner p v) 8)))
.

Definition PricesLaw : Prop :=
  both (distinct rate) (order rate 548)
.

Definition EightLaw : Prop :=
  offered (winner rate 548) 8
.

Definition LoneLaw : Prop :=
  allQ (fun xs => iffP (ranked xs) (represented xs))
.

Definition CountLaw : Prop :=
  exactCount ranked 61
.

Definition TogetherLaw : Prop :=
  allF (fun p => allN (fun v => allN (fun i => allN (fun j => allN (fun k =>
    allQ (fun zs => given (distinct p) (given (regular i j k zs)
      (given (winner p v (pieces i j k zs)) (compatible i j k zs)))))))))
.

Definition PreserveLaw : Prop :=
  allF (fun p => allN (fun v => given (distinct p) (distinct (raised p v))))
.

Definition TransferLaw : Prop :=
  allF (fun p => allN (fun v => allQ (fun xs =>
    iffP (totalWin (raised p v) (target v) xs) (winner p v xs))))
.

Definition SurviveLaw : Prop :=
  allQ (fun xs => iffP (survives xs) (ranked xs))
.

Definition GlobalLaw : Prop :=
  exactCount survives 61
.

Definition IncreaseLaw : Prop :=
  both (distinct (raised rate 548)) (offered (totalWin (raised rate 548) (target 548)) 8)
.

Theorem threshold_law : ThresholdLaw.
Proof.
  exact Delivery16.threshold.
Qed.

Theorem minimum_law : MinimumLaw.
Proof.
  exact CutBounds.floor.
Qed.

Theorem catalogue_law : CatalogueLaw.
Proof.
  exact All16.catalogue.
Qed.

Theorem census_law : CensusLaw.
Proof.
  exact Roster16.number.
Qed.

Theorem pool_law : PoolLaw.
Proof.
  exact (conj eq_refl Rates16.pure_small).
Qed.

Theorem price_law : PriceLaw.
Proof.
  exact Rates16.price.
Qed.

Theorem average_law : AverageLaw.
Proof.
  intros p v i j k zs g h.
  split.
  - exact (Cheap16.paid_if p v i j k zs (Rates16.quote _ _ (proj1 (Rates16.price _ _) h)) g).
  - exact (Cheap16.all_paid p v i j k zs g).
Qed.

Theorem upper_law : UpperLaw.
Proof.
  exact AtMost16.upper.
Qed.

Theorem prices_law : PricesLaw.
Proof.
  exact (conj Eight16.injective Eight16.no_less).
Qed.

Theorem eight_law : EightLaw.
Proof.
  exact Eight16.reached.
Qed.

Theorem lone_law : LoneLaw.
Proof.
  exact Winning16.iff_pure.
Qed.

Theorem count_law : CountLaw.
Proof.
  exact Winning16.count_lone.
Qed.

Theorem together_law : TogetherLaw.
Proof.
  exact Joint16.consistent.
Qed.

Theorem preserve_law : PreserveLaw.
Proof.
  exact Whole16.preserves.
Qed.

Theorem transfer_law : TransferLaw.
Proof.
  exact Whole16.transfer.
Qed.

Theorem survive_law : SurviveLaw.
Proof.
  exact Whole16.survivor.
Qed.

Theorem global_law : GlobalLaw.
Proof.
  exact Whole16.global_count.
Qed.

Theorem increase_law : IncreaseLaw.
Proof.
  exact (conj (Whole16.preserves _ _ Eight16.injective) Whole16.global_eight).
Qed.
