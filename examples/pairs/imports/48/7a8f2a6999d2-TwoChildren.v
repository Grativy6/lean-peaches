From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import HeadDegree DiskBudget MoveDisk SplitBudget Selected.

Lemma deepAt p q v i (s:stretch p q) (h:floor_at v p) :
  (bits (i+v)|atC q i).
Proof.
  rewrite s,concat. apply times_dvd;[apply Z.divide_refl|apply h].
Qed.

Lemma constant_at p q v (s:stretch p q) (h:floor_at v p)
    (single:~(bits (S v)|atC p O)) : edge v 0 q.
Proof.
  split.
  - intro j. apply (lower _ (j+v)%nat);[lia|exact (deepAt _ _ v j s h)].
  - split.
    + rewrite s. change (bits 0) with 1. rewrite Z.mul_1_l. exact single.
    + intros j high. apply (lower _ (j+v)%nat);[lia|exact (deepAt _ _ v j s h)].
Qed.
Lemma linear_at p q v (s:stretch p q) (h:floor_at v p)
   (even:(bits (S v)|atC p O)) (odd:~(bits (S v)|atC p 1)) : edge (S v) 1 q.
Proof.
  split.
  - intros [|j].
    + rewrite s. change (bits 0) with 1. now rewrite Z.mul_1_l.
    + apply (lower _ (S j+v)%nat);[lia|exact (deepAt _ _ v _ s h)].
  - split.
    + rewrite s. replace (S (S v)) with (1+S v)%nat by lia. rewrite concat.
      now rewrite Z.mul_divide_cancel_l by apply nonzero.
    + intros j high. apply (lower _ (j+v)%nat);[lia|exact (deepAt _ _ v j s h)].
Qed.

Lemma down01 p l r v i (cost:edge v i p) (small:(i<=1)%nat)
    (a:stretch p l) (b:stretch (move p) r) :
    exists j k u w,edge u j l /\ edge w k r /\ (j+k=i /\ u<=S v /\ w<=S v)%nat.
Proof.
  destruct cost as [f [low m]].
  pose proof (entire _ _ f) as g.
  pose proof (triple_info v p f ltac:(intros i0 h;apply m;lia)) as [z t].
  assert (ct:(bits (S v)|atC p 2)) by (apply m;lia).
  destruct i as [|j].
  - assert (ln:(bits (S v)|atC p 1)) by (apply m;lia).
    exists O,O,v,v. split;[exact (constant_at _ _ _ a f low)|].
    split;[apply (constant_at _ _ _ b g);tauto|lia].
  - assert (j=0%nat) by lia. subst j.
    destruct (Z.BoolSpec_divide (bits (S v)) (atC p O)) as [even|odd].
    + exists 1%nat,O,(S v),v.
      split;[exact (linear_at _ _ _ a f even low)|].
      split;[apply (constant_at _ _ _ b g);tauto|lia].
    + exists O,1%nat,v,(S v).
      split;[exact (constant_at _ _ _ a f odd)|].
      split;[apply (linear_at _ _ _ b g);tauto|lia].
Qed.

(* With parent degree two, a positive left degree prevents a loss. *)
Lemma down2 p l r v j (cost:edge v 2 p) (keep:rank j l) (live:(1<=j<=2)%nat)
    (a:stretch p l) (b:stretch (move p) r) :
    exists k w,edge w k r /\ (j+k=2 /\ w<=S v)%nat.
Proof.
  destruct cost as [f [low m]].
  pose proof (entire _ _ f) as g.
  pose proof (triple_info v p f m) as [z t].
  assert (even:(bits (S v)|atC p O)).
  { destruct (Z.BoolSpec_divide (bits (S v)) (atC p O)) as [ok|no];[auto|].
    assert (bad:rank O l) by (exists v;exact (constant_at _ _ _ a f no)).
    pose proof (deg_unique _ _ _ keep bad). lia. }
  destruct (Z.BoolSpec_divide (bits (S v)) (atC p 1)) as [again|odd].
  - exists O,v. split;[apply (constant_at _ _ _ b g);tauto|].
    destruct (Nat.eq_dec j 2) as [yes|no];[lia|].
    assert (j=1%nat) by lia. subst j.
    destruct keep as [u [_ [early late]]].
    assert (paid:(bits (S (S v))|atC l 1)).
    { rewrite a. change (S (S v)) with (1+S v)%nat.
      rewrite concat. apply times_dvd;[apply Z.divide_refl|auto]. }
    assert (big:(S v<u)%nat).
    { destruct (le_dec u (S v));[exfalso;apply early;apply (lower _ (S(S v)));[lia|exact paid]|lia]. }
    specialize (late 2%nat ltac:(lia)). exfalso;apply low.
    apply (lower (2+S v)%nat (S u)) in late;[|lia].
    rewrite concat,a in late. now rewrite Z.mul_divide_cancel_l in late by apply nonzero.
  - exists 1%nat,(S v). split;[apply (linear_at _ _ _ b g);tauto|].
    assert (live1:rank 1 l) by (exists (S v);exact (linear_at _ _ _ a f even odd)).
    pose proof (deg_unique _ _ _ keep live1);lia.
Qed.
