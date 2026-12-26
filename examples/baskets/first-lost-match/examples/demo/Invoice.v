From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames LineItems Shortest Withheld Redactions KeepQuotes FirstReview.
Lemma change_pool {t m k : nat} {d : Menu} {p q : Pool}
    (e : forall j,j<m -> p j=q j) (a : Safe t m k d p) : Safe t m k d q.
Proof. intro w. destruct (a w) as [j [[hj v] good]].
  exists j. split;[split;[assumption|]|assumption].
  unfold eqB. rewrite <- (e j hj). exact v. Qed.

Definition raw0 (i b : nat) : bool := nth b (nth i [[true;false];[false;true];[false;false];[false;false]] []) false.
Definition groups0 (a : nat) : nat := nth a [0;0;1;0] 0.
Definition kept0 (a : nat) : nat := nth a [0;1;2] 0.

Definition diff0 : Menu := Delta 2 raw0 groups0 kept0 0.
Theorem claim_0 : Whole 3 3 diff0.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 3 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff1 : Menu := Delta 2 raw0 groups0 kept0 1.
Theorem claim_1 : Whole 3 3 diff1.
Proof. exists 1. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 3 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff2 : Menu := Delta 2 raw0 groups0 kept0 2.
Theorem claim_2 : Whole 3 3 diff2.
Proof. exists 2. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 3 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff3 : Menu := Delta 2 raw0 groups0 kept0 3.
Definition view3 (a : nat) : nat := nth a [0;1;2] 0.
Definition reply3 (a : nat) : nat := nth a [0;1;2] 0.
Definition slot3 (a : nat) : nat := nth a [0;1;2] 0.
Theorem exhibit_3 : both (deny (Whole 3 3 diff3)) (both (Exposes 3 3 3 diff3 view3)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view3 a) 3) (both (ltN (reply3 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff3 (reply3 a) (view3 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 3 3 3 diff3 view3).
  { intros x hx. unfold ltN in hx.
    exists (slot3 x).
    do 3 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 3 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 3 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool3_1 : Pool := After diff3 Start 0.
Definition pool3_3 : Pool := After diff3 pool3_1 1.
Lemma lower3_3 : Safe 3 3 0 diff3 pool3_3.
Proof. apply (proj2 (base_law 3 3 diff3 pool3_3)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower3_1 : Safe 3 3 1 diff3 pool3_1.
Proof. apply (proj2 (choice_law 3 3 0 diff3 pool3_1)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower3_3|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower3_0 : Safe 3 3 2 diff3 Start.
Proof. apply (proj2 (choice_law 3 3 1 diff3 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower3_1|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_3 : Minimum 3 3 3 diff3 view3.
Proof. exact (proj2 (positive_law 3 3 2 diff3 view3) (conj (proj1 (proj2 exhibit_3)) lower3_0)). Qed.

Theorem report_0 (h : nat) (hh : 0<h) : Earliest 2 h 4 raw0 groups0 3 kept0 3.
Proof. assert (fit : Fits 3 4 kept0).
  { intros b hb. unfold ltN in hb.
    do 3 (destruct b as [|b];[apply Nat.ltb_lt;reflexivity|]).
    lia. }
  apply (proj2 (FirstReview.price_law 2 h 4 raw0 groups0 3 kept0 3 hh fit)).
  split;[exists 3;split;[unfold ltN;lia|exists view3;exact claim_3]|].
  intros b hb. unfold ltN in hb.
  destruct b as [|b];[left;exact claim_0|].
  destruct b as [|b];[left;exact claim_1|].
  destruct b as [|b];[left;exact claim_2|].
  destruct b as [|b];[right;exists 3;split;[exists view3;exact claim_3|unfold leN;lia]|].
  lia. Qed.
Theorem witness_0 (h : nat) (hh : 0<h) : both (InScope 2 h 4 raw0 groups0 (Screen 2 raw0 groups0 3))
    (both (FitsView (addN 2 h) 3 (Screen 2 raw0 groups0 3) (Lift 2 raw0 3 view3) 3)
      (deny (Has (addN 2 h) 3 3 (Pull kept0 (Screen 2 raw0 groups0 3)) (Lift 2 raw0 3 view3)))).
Proof. destruct (FirstReview.realize_law 2 h raw0 groups0 3 kept0 3 3 view3 hh) as [a b]. split;[apply screen_law|].
  exact (conj a (proj2 (view_law _ _ _ _ _) (b (proj1 claim_3)))). Qed.
