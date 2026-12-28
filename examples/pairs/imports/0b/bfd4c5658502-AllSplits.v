From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import HeadDegree DiskBudget Motion Peg Selected QuietSpan
  TwoPegs ThreeLevels BandPrices PayEarly.
Require DepthWords.
Local Opaque headrow.

Definition event (r:Z) q :=
  if r=?0 then ((q<=?13)%nat || (q=?70)%nat)%bool
  else ((q<=?9)%nat || (q=?72)%nat)%bool.
Lemma active_book :
    forallb (fun a=>((1<=?DepthWords.width a)%nat &&
      event (DepthWords.tail a mod 2) (DepthWords.whenAt a))) DepthWords.book=true.
Proof. vm_compute;reflexivity. Qed.

Lemma silence x d (stop:event (x mod 2) d=false) : DepthWords.charge x d=O.
Proof.
  unfold DepthWords.charge. rewrite DepthWords.same.
  destruct (DepthWords.marked x d) eqn:p;[|reflexivity].
  apply existsb_exists in p as [a [m e]].
  pose proof (proj1 (forallb_forall _ _) active_book _ m) as seen.
  apply andb_true_iff in seen as [lo ok]. apply Nat.leb_le in lo.
  apply andb_true_iff in e as [atD test]. apply Nat.eqb_eq in atD.
  unfold DepthWords.hits in test. apply Z.eqb_eq in test.
  rewrite atD,<-test in ok.
  rewrite (Z.mod_mod_divide _ _ _ (DepthWords.small 1 _ lo)) in ok.
  change (DepthWords.size 1) with 2 in ok. congruence.
Qed.

Lemma rest k b g D d (h:anchorAt k b g D)
    (mid:(8+g<d)%nat) (fresh:d<>D) : drops k 138 d O.
Proof.
  destruct (lt_dec d D).
  - exact (interior k b g D d h ltac:(lia)).
  - exact (gone k b g D d h ltac:(lia)).
Qed.

Theorem classify k d (lo:(8<=d)%nat) :
    drops k 138 d (DepthWords.charge (Z.of_nat k) d).
Proof.
  pose proof (Z.mod_pos_bound (Z.of_nat k) 2 ltac:(lia)).
  destruct (Z.eq_dec (Z.of_nat k mod 2) 0) as [p|u].
  - destruct (Nat.eq_dec d 8) as [->|n8];[apply even8;auto|].
    destruct (Nat.eq_dec d 9) as [->|n9];[apply even9;auto|].
    destruct (Nat.eq_dec d 10) as [->|n10];[apply even10;auto|].
    destruct (Nat.eq_dec d 11) as [->|n11];[apply even11;auto|].
    destruct (Nat.eq_dec d 12) as [->|n12];[apply even12;auto|].
    destruct (Nat.eq_dec d 13) as [->|n13];[apply even13;auto|].
    destruct (Nat.eq_dec d 70) as [->|n70];[apply even70;auto|].
    rewrite silence by (unfold event;rewrite p,Z.eqb_refl;apply orb_false_iff;
      split;[apply Nat.leb_gt|apply Nat.eqb_neq];lia).
    exact (rest _ _ _ _ d (on_even k p) ltac:(lia) n70).
  - assert (p:Z.of_nat k mod 2=1) by lia.
    destruct (Nat.eq_dec d 8) as [->|n8];[apply odd8;auto|].
    destruct (Nat.eq_dec d 9) as [->|n9];[apply odd9;auto|].
    destruct (Nat.eq_dec d 72) as [->|n72];[apply odd72;auto|].
    rewrite silence by (unfold event;rewrite p;apply orb_false_iff;
      split;[apply Nat.leb_gt|apply Nat.eqb_neq];lia).
    exact (rest _ _ _ _ d (on_odd k p) ltac:(lia) n72).
Qed.

Theorem every_depth k d n (lo:(8<=d)%nat) :
    drops k 138 d n <-> n=DepthWords.tag (Z.of_nat k) d.
Proof.
  pose proof (classify k d lo) as done.
  unfold DepthWords.charge in done. rewrite DepthWords.same in done.
  split;[intro m;exact (drop_unique _ _ _ _ _ m done)|intros ->;exact done].
Qed.
