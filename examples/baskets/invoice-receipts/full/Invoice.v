From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames LineItems Shortest.
Lemma change_pool {t m k : nat} {d : Menu} {p q : Pool}
    (e : forall j,j<m -> p j=q j) (a : Safe t m k d p) : Safe t m k d q.
Proof. intro w. destruct (a w) as [j [[hj v] good]].
  exists j. split;[split;[assumption|]|assumption].
  unfold eqB. rewrite <- (e j hj). exact v. Qed.

Definition diff0 (i b : nat) : bool := nth b (nth i [[true;false;false;false];[false;true;false;false];[false;false;true;false]] []) false.
Definition view0 (a : nat) : nat := nth a [0;1;2] 0.
Definition reply0 (a : nat) : nat := nth a [0;1;2] 0.
Definition slot0 (a : nat) : nat := nth a [0;1;2] 0.
Theorem exhibit_0 : both (deny (Whole 4 3 diff0)) (both (Exposes 4 3 3 diff0 view0)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view0 a) 4) (both (ltN (reply0 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff0 (reply0 a) (view0 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 4 3 3 diff0 view0).
  { intros x hx. unfold ltN in hx.
    exists (slot0 x).
    do 3 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 3 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 3 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool0_1 : Pool := After diff0 Start 0.
Definition pool0_3 : Pool := After diff0 pool0_1 1.
Lemma lower0_3 : Safe 4 3 0 diff0 pool0_3.
Proof. apply (proj2 (base_law 4 3 diff0 pool0_3)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower0_1 : Safe 4 3 1 diff0 pool0_1.
Proof. apply (proj2 (choice_law 4 3 0 diff0 pool0_1)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower0_3|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower0_0 : Safe 4 3 2 diff0 Start.
Proof. apply (proj2 (choice_law 4 3 1 diff0 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower0_1|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_0 : Minimum 4 3 3 diff0 view0.
Proof. exact (proj2 (positive_law 4 3 2 diff0 view0) (conj (proj1 (proj2 exhibit_0)) lower0_0)). Qed.
