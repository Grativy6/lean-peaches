From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import DiskBudget HeadDegree Peg Motion.

(* Compare two edges by order first. If the orders coincide, the term
   with the larger surviving degree decides. No equality of both keys
   occurs in the applications here. *)
Definition sits h i g j := (h<g \/ (h=g /\ j<i))%nat.

Lemma stronger h i g j p q r (a:edge h i p) (b:edge g j q)
    (lt:sits h i g j) (eq:forall k, atC r k=atC p k + atC q k) :
    edge h i r.
Proof.
  destruct a as [f [m later]],b as [F [M rest]].
  assert (above:forall k,(i<=k)%nat->(bits (S h)|atC q k)).
  { intros k low. destruct lt as [lo|[-> diff]];[apply (lower _ g);[lia|auto]|apply rest;lia]. }
  split.
  - intro k;rewrite eq. apply Z.divide_add_r;[auto|apply (lower _ g);[unfold sits in lt;lia|auto]].
  - split;[rewrite eq;apply keep_odd;auto|].
    intros k more;rewrite eq;apply Z.divide_add_r;[auto|apply above;lia].
Qed.

Definition matchesAt (k:nat) (b:Z) t := Z.eqb (Z.of_nat k mod bits t) (b mod bits t).
Definition selected k b t i j : nat := if matchesAt k b t then i else j.

Lemma tag_here w (p:(8<=w)%nat) : tag 138 w 138=1%nat.
Proof. apply tag_true. change (bits w|0). apply Z.divide_0_r. Qed.
Lemma tag_across w (p:(8<=w)%nat) : tag (138+bits w) (S w) 138=0%nat.
Proof.
  pose proof (proj2 (proj2 (displaced _ p))) as H. unfold tag. change (Z.of_nat 138) with 138.
  rewrite H. destruct (Nat.eqb_spec w (S w));[lia|reflexivity].
Qed.

Lemma exact_or_same k l (par:(bits 1|delta k l)) :
    k=l \/ exists r,(1<=r)%nat /\ preciseOrder r (delta k l).
Proof.
  destruct (Z.eq_dec (delta k l) 0) as [e|n];[left;unfold delta in e;lia|right].
  destruct (extract _ n) as [u eq].
  assert (v:preciseOrder (depth (delta k l)) (delta k l)).
  { apply sure;exists u;rewrite eq at 1;ring. }
  exists (depth (delta k l)). split;[|auto].
  destruct (le_dec 1 (depth (delta k l)));[auto|].
  exfalso; apply (proj2 v). apply (lower _ 1);[lia|assumption].
Qed.

Lemma price_test k l t r (ord:preciseOrder r (delta k l)) :
    matchesAt k (Z.of_nat l) t=true <-> (t<=r)%nat.
Proof.
  unfold matchesAt. rewrite Z.eqb_eq,WordLifts.mod_equal.
  change ((bits t|delta k l) <-> (t<=r)%nat).
  split;[|intro le;exact (lower t r _ le (proj1 ord))].
  intro d. destruct (le_dec t r);[auto|exfalso].
  apply (proj2 ord);exact (lower (S r) t _ ltac:(lia) d).
Qed.

Lemma glue p q u : atC p u=atC q u+atC (minus p q) u.
Proof. rewrite sub_at;ring. Qed.

Definition priced k w a d j := exists v,(v<=w+275)%nat /\ edge v j (headrow k a d 145).
Lemma paid_for k w a d j : priced k w a d j -> read145 k w a d j.
Proof. intros [u [f g]]. exists u. split;[lia|assumption]. Qed.
Lemma choose k w a d l i t j (loc:site w a d) (cap:(w<=73)%nat)
    (par:(bits 1 | delta k l)) (small:(t<=138)%nat)
    (measured:edge (w+137+t) i (headrow l a d 145)) (tg:tag a d 138=j) (apart:i<>j) :
    priced k w a d (selected k (Z.of_nat l) (if (j <? i)%nat then t else S t) i j).
Proof.
  destruct (exact_or_same k l par) as [->|[r [hi ord]]].
  - unfold selected,matchesAt. rewrite Z.eqb_refl. eexists. split;[|exact measured]. lia.
  - pose proof (travels _ _ _ _ _ _ loc cap hi ord) as q. rewrite tg in q.
    assert (eq:forall u,atC (headrow k a d 145) u=
        atC (headrow l a d 145) u+atC (jump k l a d 145) u).
    { intro u. exact (glue _ _ u). }
    set (v:=if (j <? i)%nat then t else S t).
    pose proof (price_test _ _ v _ ord) as b. unfold selected.
    destruct (matchesAt k (Z.of_nat l) v).
    + exists (w+137+t)%nat. split;[lia|].
      apply (stronger _ _ _ _ _ _ _ measured q);[|exact eq].
      unfold sits. unfold v in b. destruct (Nat.ltb_spec j i);lia || intuition lia.
    + exists (w+137+r)%nat.
      assert (zz:(r<t \/ (r=t /\ i<j))%nat).
      { unfold v in *. destruct (Nat.ltb_spec j i);intuition lia. }
      split;[lia|]. apply (stronger _ _ _ _ _ _ _ q measured).
      * unfold sits;lia.
      * intro u;rewrite Z.add_comm;apply eq.
Qed.
