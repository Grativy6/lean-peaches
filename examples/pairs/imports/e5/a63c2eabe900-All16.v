From Stdlib Require Import List Arith Lia Bool Permutation.
Require Import Covers16 CutBounds Balance16 Pieces16 Good16.
Import ListNotations.

Lemma tips x : spare x=true ->
  (if x<?32 then L x=1 /\ H x=0 else L x=0 /\ H x=1).
Proof.
  intro h.
  assert (e:forallb (fun x=>if x<?32 then (L x=?1)&&(H x=?0) else (L x=?0)&&(H x=?1))
    outposts=true) by (vm_compute;reflexivity).
  pose proof (proj1 (forallb_forall _ _) e _ (proj2 (outpost x) h)) as t.
  cbn beta in t. destruct (x<?32);rewrite Bool.andb_true_iff,!Nat.eqb_eq in t;exact t.
Qed.

Lemma price_extras p xs :
   bill (fun x=>bill p (eight x)) (extras xs) =
   length (extras xs) * bill p base8 + bill L xs * p 32 + bill H xs * p 33 + bill p (extras xs).
Proof.
  unfold extras. induction xs as [|x s h];[reflexivity|].
  cbn [filter]. destruct (spare x) eqn:m.
  - cbn [bill length]. unfold eight at 1. rewrite add,h.
    pose proof (tips x m) as t. unfold tip. destruct (x<?32);
      destruct t as [u v];rewrite u,v;cbn [bill];ring.
  - pose proof (split_cost x) as r. unfold flag at 1 in r. rewrite m in r.
    cbn [bill]. replace (L x) with 0 by lia. replace (H x) with 0 by lia. exact h.
Qed.

Lemma ordinary_case xs : wins xs -> length xs=16 -> Tight xs ->
   qty 48 xs=0 -> qty 17 xs=0 -> listed xs.
Proof.
  intros h n t e f. pose proof (extra_length xs) as u. destruct t.
  left. exists (qty 1 xs+qty 64 xs-4),(qty 33 xs-bill H xs),(qty 32 xs-bill L xs),(extras xs).
  split.
  - split;[intros x m;apply outpost;apply filter_In in m;tauto|lia].
  - apply same_bills. intro p. rewrite pieces_cost,price_extras,bill_parts by assumption.
    rewrite e,f. cbn [a4 b4 c4 base8 bill]. rewrite u.
    remember (qty 1 xs+qty 64 xs-4) as i.
    remember (qty 33 xs-bill H xs) as j.
    remember (qty 32 xs-bill L xs) as k.
    replace (qty 1 xs) with (i+j+bill L xs+bill H xs) by lia.
    replace (qty 64 xs) with (i+k+bill L xs+bill H xs) by lia.
    replace (qty 16 xs) with (i+j+k+2*(bill L xs+bill H xs)) by lia.
    replace (qty 49 xs) with (i+j+k+2*(bill L xs+bill H xs)) by lia.
    replace (qty 32 xs) with (k+bill L xs) by lia.
    replace (qty 33 xs) with (j+bill H xs) by lia. ring.
Qed.

Lemma complete xs : wins xs -> length xs=16 -> listed xs.
Proof.
  intros h n. pose proof (tight xs h n) as t.
  destruct (Nat.eq_dec (qty 48 xs+qty 17 xs) 0) as [none|other].
  - apply (ordinary_case xs h n t);lia.
  - right. destruct t. pose proof (extra_length xs).
    pose proof (edgeA _ h). pose proof (edgeB _ h).
    pose proof (spareA _ h). pose proof (spareB _ h).
    assert (size:length (extras xs)=2) by lia.
    destruct (Nat.eq_dec (qty 48 xs) 1).
    + left. apply same_bills. intro p. rewrite (bill_parts xs h n).
      pose proof (extras_pair xs 31 50 size ltac:(lia) eq_refl eq_refl ltac:(lia) ltac:(lia)) as P.
      rewrite (rearrange p _ _ P).
      replace (qty 1 xs) with 2 by lia.
      replace (qty 16 xs) with 3 by lia.
      replace (qty 49 xs) with 4 by lia.
      replace (qty 64 xs) with 2 by lia.
      replace (qty 32 xs) with 1 by lia.
      replace (qty 33 xs) with 1 by lia.
      replace (qty 48 xs) with 1 by lia.
      replace (qty 17 xs) with 0 by lia.
      cbn [bill relay]. ring.
    + right. apply same_bills. intro p. rewrite (bill_parts xs h n).
      pose proof (extras_pair xs 15 34 size ltac:(lia) eq_refl eq_refl ltac:(lia) ltac:(lia)) as P.
      rewrite (rearrange p _ _ P).
      replace (qty 1 xs) with 2 by lia.
      replace (qty 16 xs) with 4 by lia.
      replace (qty 49 xs) with 3 by lia.
      replace (qty 64 xs) with 2 by lia.
      replace (qty 32 xs) with 1 by lia.
      replace (qty 33 xs) with 1 by lia.
      replace (qty 48 xs) with 0 by lia.
      replace (qty 17 xs) with 1 by lia.
      cbn [bill mirror]. ring.
Qed.

Theorem catalogue xs : listed xs <-> wins xs /\ length xs=16.
Proof. split;[apply listed_ok|intros [a b];exact (complete _ a b)]. Qed.
