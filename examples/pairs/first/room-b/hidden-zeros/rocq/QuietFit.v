From Stdlib Require Import Arith ZArith Lia.
Require SeriesHead CenteredPairs PrefixCost ProbePrice.
Open Scope nat_scope.

Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition matchesAt := PrefixCost.matches.
Definition fee := PrefixCost.cost.
Definition input := CenteredPairs.coeff.
Definition factor := Nat.divide.
Definition congruent d (p q:SeriesHead.seq) (i:nat) := (Z.of_nat d|p i-q i)%Z.
Definition monic (p:SeriesHead.seq) := p 0=1%Z.
Definition allSeries (P:SeriesHead.seq->Prop) := forall coeffs,P coeffs.
Definition unitRow := SeriesHead.one.
Definition tilted := PrefixCost.bad.
Definition fit p f r s := SeriesHead.model p r (Z.of_nat s) f.
Definition allZ (P:Z->Prop) := forall x:Z,P x.
Definition sample r t s f x :=
  (Z.of_nat t|Z.of_nat s*ProbePrice.eval f x (ProbePrice.index r))%Z.

Definition Same : nat -> nat -> Prop :=
fun d r => allSeries (fun p => allSeries (fun q => implies (monic p) (implies (monic q)
  (implies (allN (fun i => implies (leN i r) (congruent d p q i)))
    (allN (fun s => iffP (matchesAt p r s) (matchesAt q r s)))))))
.

Definition OriginalLaw : Prop :=
allN (fun m => allN (fun s => implies (ltN 0 s)
   (iffP (matchesAt (input m) m s) (factor (fee m m) s))))
.

Definition PrefixLaw : Prop :=
allN (fun m => allN (fun r => allN (fun s => implies (leN r m) (implies (ltN 0 s)
   (iffP (matchesAt (input m) r s) (factor (fee m r) s))))))
.

Definition SampleLaw : Prop :=
allN (fun m => allN (fun r => allN (fun t => allN (fun s =>
 allSeries (fun f => allZ (fun x =>
   implies (leN r m) (implies (ltN 0 t) (implies (ltN 0 s)
     (implies (fit (input m) f r t)
       (iffP (sample r t s f x) (matchesAt (input m) r s)))))))))))
.

Definition FourLaw : Prop :=
allN (fun r => Same 4 r)
.

Definition TwoLaw : Prop :=
both (negP (Same 2 2)) (both (matchesAt unitRow 2 1)
  (both (negP (matchesAt tilted 2 1)) (matchesAt tilted 2 2)))
.

Theorem original_law : OriginalLaw.
Proof. intros m s S. exact (PrefixCost.any_prefix m m s S). Qed.
Theorem prefix_law : PrefixLaw.
Proof. intros m r s _ S. exact (PrefixCost.any_prefix m r s S). Qed.
Theorem sample_law : SampleLaw.
Proof.
  intros m r t s f x _ T S F. unfold ltN in T,S.
  exact (ProbePrice.sample m r (Z.of_nat t) f x (Z.of_nat s) ltac:(lia) F ltac:(lia)).
Qed.
Theorem four_law : FourLaw.
Proof. intros r p q P Q A s. exact (PrefixCost.congruent r s p q P Q A). Qed.

Lemma trivial_fit : matchesAt unitRow 2 1.
Proof.
  exists unitRow. split;[easy|]. intros i J.
  unfold SeriesHead.sq,unitRow. rewrite SeriesHead.id1.
  change (SeriesHead.one i=1*1*SeriesHead.one i)%Z. ring.
Qed.
Theorem two_law : TwoLaw.
Proof.
  split.
  - intro H. apply PrefixCost.small_failure.
    refine (proj1 (H unitRow tilted eq_refl eq_refl _ 1) trivial_fit).
    intros [|[|i]] J;unfold congruent,unitRow,tilted,SeriesHead.one,PrefixCost.bad;
      [exists 0%Z|exists (-1)%Z|exists 0%Z];easy.
  - exact (conj trivial_fit (conj PrefixCost.small_failure PrefixCost.small_fit)).
Qed.
