From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import HeadDegree DiskBudget MoveDisk.

Lemma even_sum v x y (a:(bits v|x)) (b:(bits v|y)) :
    (bits (S v)|x+y) <-> ((bits (S v)|x) <-> (bits (S v)|y)).
Proof.
  destruct a as [u ->],b as [w ->].
  assert (strip:forall z,(bits (S v)|z*bits v) <-> (2|z)).
  { intro t. rewrite twice. split;intros [r H].
    - exists r. apply (Z.mul_reg_r _ _ _ (nonzero v)). rewrite <-Z.mul_assoc. assumption.
    - exists r. rewrite H. ring. }
  rewrite <-Z.mul_add_distr_r,!strip.
  repeat rewrite <-Z.mod_divide by lia.
  pose proof (Z.mod_pos_bound u 2 ltac:(lia)); pose proof (Z.mod_pos_bound w 2 ltac:(lia)).
  rewrite Z.add_mod by lia.
  assert (a:u mod 2=0 \/ u mod 2=1) by lia.
  assert (b:w mod 2=0 \/ w mod 2=1) by lia.
  destruct a as [a|a],b as [b|b];rewrite a,b;cbn;intuition congruence.
Qed.

Lemma tail0 p i : atC (tl p) i=atC p (S i).
Proof. destruct p;[change (atC [] i=atC [] (S i));rewrite !void;reflexivity|reflexivity]. Qed.
Lemma entire v p : floor_at v p -> floor_at v (move p).
Proof.
  induction p as [|x p ih];intros f j.
  - rewrite void;apply Z.divide_0_r.
  - assert (part:floor_at v (move p)) by (apply ih;intro i;apply (f (S i))).
    destruct j.
    + rewrite move0. apply Z.divide_add_r;[apply f|apply part].
    + rewrite move1. apply Z.divide_add_r;apply part.
Qed.

Lemma child_info v p
    (tail:forall i, (2<i)%nat->(bits (S v)|atC p i)) :
    (bits (S v)|atC (move p) O-(atC p O+(atC p 1+atC p 2))) /\
    (bits (S v)|atC (move p) 1-(atC p 1+2*atC p 2)).
Proof.
  assert (q:floor_at (S v) (move (tl (tl (tl p))))).
  { apply entire. intro i. rewrite !tail0. apply tail;lia. }
  split.
  - rewrite (move0 p),(move0 (tl p)),(move0 (tl (tl p))),!tail0.
    ring_simplify. apply q.
  - rewrite (move1 p),(move1 (tl p)),(move1 (tl (tl p))).
    rewrite (move0 (tl p)),(move0 (tl (tl p))),!tail0.
    destruct (q O) as [a A],(q 1%nat) as [b B].
    rewrite A,B. exists (3*a+b). ring.
Qed.

Lemma triple_info v p (f:floor_at v p)
    (tail:forall i,(2<i)%nat->(bits (S v)|atC p i)) :
   ((bits (S v)|atC (move p) O) <->
      ((bits (S v)|atC p O) <-> ((bits (S v)|atC p 1) <-> (bits (S v)|atC p 2)))) /\
   ((bits (S v)|atC (move p) 1) <-> (bits (S v)|atC p 1)).
Proof.
  destruct (child_info _ _ tail) as [a b].
  split.
  - rewrite <- (even_sum _ _ _ (f 1%nat) (f 2%nat)),
      <- (even_sum _ _ _ (f O) (Z.divide_add_r _ _ _ (f 1%nat) (f 2%nat))).
    split;intros h.
    + replace (atC p O+(atC p 1+atC p 2)) with
       (atC (move p) O-(atC (move p) O-(atC p O+(atC p 1+atC p 2)))) by ring.
      now apply Z.divide_sub_r.
    + rewrite <-(Z.sub_add (atC p O+(atC p 1+atC p 2)) (atC (move p) O)).
      now apply Z.divide_add_r.
  - assert (dv:(bits (S v)|atC (move p) 1-atC p 1)).
    { destruct b as [u h],(f 2%nat) as [w e].
      exists (u+w). rewrite twice in *. lia || nia. }
    split;intro h.
    + replace (atC p 1) with (atC (move p) 1-(atC (move p) 1-atC p 1)) by ring.
      now apply Z.divide_sub_r.
    + replace (atC (move p) 1) with (atC (move p) 1-atC p 1+atC p 1) by ring.
      now apply Z.divide_add_r.
Qed.
