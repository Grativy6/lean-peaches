From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import HeadDegree DiskBudget Selected Motion Peg TwoPegs TwelveChecks ThreeLevels QuietSpan.
Local Opaque headrow bits.

Lemma branch k b d i t
    (a:(8<=d<=73)%nat) (s:0<=b) (p:(bits 1|Z.of_nat k-b)) (low:(t<=138)%nat)
    (h:edge (d+137+t) i (headrow (Z.to_nat b) 138 d 145)) (diff:i<>1%nat) :
    priced k d 138 d (selected k b (if (1 <? i)%nat then t else S t) i 1).
Proof.
  assert (q:(bits 1|delta k (Z.to_nat b))) by (unfold delta;rewrite Z2Nat.id by assumption;exact p).
  pose proof (choose _ _ _ _ _ _ _ _ (ordinary d (proj1 a)) (proj2 a) q low h
     (tag_here d (proj1 a)) diff) as r.
  rewrite Z2Nat.id in r by assumption. exact r.
Qed.

Lemma degree3 k b g D d (h:anchorAt k b g D) (range:(8<=d<=8+g)%nat) :
    priced k d 138 d (selected k b (2*d-9)%nat 3 1).
Proof.
  destruct h as [a t f s p].
  refine (branch k b d 3 (2*d-9)%nat ltac:(lia) s p ltac:(lia) _ ltac:(lia)).
  pose proof (read_price _ (d-8)%nat _ f) as v.
  replace (8+(d-8))%nat with d in v by lia.
  replace (d+137+(2*d-9))%nat with ((d-8)*3+152)%nat by lia.
  exact (front _ _ _ v ltac:(lia)).
Qed.

Lemma degree2 k b g D d (h:anchorAt k b g D) (range:(8+g<d<=D)%nat) :
    priced k d 138 d (selected k b (d+g-1)%nat 2 1).
Proof.
  destruct h as [a t f s p].
  refine (branch k b d 2 (d+g-1)%nat ltac:(lia) s p ltac:(lia) _ ltac:(lia)).
  pose proof (read_price _ (d-8)%nat _ f) as v.
  replace (8+(d-8))%nat with d in v by lia.
  replace (d+137+(d+g-1))%nat with ((d-8)*2+(152+g))%nat by lia.
  exact (centre _ _ _ v ltac:(lia) ltac:(lia)).
Qed.

Lemma degree0 k b g D (h:anchorAt k b g D) :
    priced k (S D) 138 (S D) (selected k b (D+g-1)%nat 0 1).
Proof.
  destruct h as [a t f s p].
  replace (D+g-1)%nat with (S (D+g-2)) by lia.
  refine (branch k b (S D) 0 (D+g-2)%nat ltac:(lia) s p ltac:(lia) _ ltac:(lia)).
  pose proof (read_price _ (S D-8)%nat _ f) as v.
  replace (8+(S D-8))%nat with (S D) in v by lia.
  replace (S D+137+(D+g-2))%nat with 281%nat by lia.
  exact (finish _ _ _ v (proj2 a) ltac:(lia)).
Qed.

Theorem gone k b g D d (h:anchorAt k b g D) (hi:(D<d)%nat) : drops k 138 d O.
Proof.
  apply (beyond k (S D));[pose proof (money _ _ _ _ h);pose proof (link _ _ _ _ h);lia| |exact hi].
  pose proof (degree0 _ _ _ _ h) as m.
  unfold selected in m. destruct (matchesAt _ _ _);[exists O|exists 1%nat];split;auto.
Qed.
Theorem centre_here k b g D d (h:anchorAt k b g D) (range:(8+g<d<=D)%nat) : middle k d.
Proof.
  pose proof (degree2 k b g D d h range) as m.
  unfold selected in m. destruct (matchesAt _ _ _);[exists 2%nat|exists 1%nat];split;[lia|auto|lia|auto].
Qed.

Theorem interior k b g D d (h:anchorAt k b g D) (range:(8+g<d<D)%nat) : drops k 138 d O.
Proof.
  apply between;[lia|apply (centre_here k b g D);[auto|lia]|apply (centre_here k b g D);[auto|lia]].
Qed.

Lemma other k d b t i
    (s:0<=b) (h:(8<=d<=72)%nat) (p:(bits 1|Z.of_nat k-b))
    (j:(0<i)%nat) (small:(t<=138)%nat)
    (right:right_test b d (d+137+t)%nat i=true) :
    priced k d (138+bits d) (S d) (selected k b t i 0).
Proof.
  assert (q:(bits 1|delta k (Z.to_nat b))) by (unfold delta;rewrite Z2Nat.id by assumption;exact p).
  assert (r:right_test (Z.of_nat (Z.to_nat b)) d (d+137+t)%nat i=true)
    by (rewrite Z2Nat.id by assumption;exact right).
  pose proof (choose _ _ _ _ _ _ _ _ (displaced d (proj1 h)) ltac:(lia) q small
      (right_ok _ _ _ _ r) (tag_across d (proj1 h)) ltac:(lia)) as u.
  rewrite Z2Nat.id,(proj2 (Nat.ltb_lt 0 i) j) in u by assumption.
  exact u.
Qed.
