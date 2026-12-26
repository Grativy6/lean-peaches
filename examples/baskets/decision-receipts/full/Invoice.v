From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames LineItems Shortest Withheld Redactions CommonTerms.
Lemma change_pool {t m k : nat} {d : Menu} {p q : Pool}
    (e : forall j,j<m -> p j=q j) (a : Safe t m k d p) : Safe t m k d q.
Proof. intro w. destruct (a w) as [j [[hj v] good]].
  exists j. split;[split;[assumption|]|assumption].
  unfold eqB. rewrite <- (e j hj). exact v. Qed.

Definition forward0 (a : nat) : nat := nth a [0;1;2;3] 0.
Definition inverse0 (a : nat) : nat := nth a [0;1;2;3] 0.
Definition given0 (i b : nat) : bool := nth b (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true]] []) false.
Definition diff0 : Menu := Pull forward0 given0.
Definition view0 (a : nat) : nat := nth a [1;3] 0.
Definition reply0 (a : nat) : nat := nth a [2;0] 0.
Definition slot0 (a : nat) : nat := nth a [1;0;0;1] 0.
Theorem exhibit_0 : both (deny (Whole 4 4 diff0)) (both (Exposes 4 4 2 diff0 view0)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view0 a) 4) (both (ltN (reply0 a) 4)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff0 (reply0 a) (view0 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 4 4 2 diff0 view0).
  { intros x hx. unfold ltN in hx.
    exists (slot0 x).
    do 4 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool0_4 : Pool := After diff0 Start 2.
Definition pool0_8 : Pool := After diff0 Start 3.
Lemma lower0_8 : Safe 4 4 0 diff0 pool0_8.
Proof. apply (proj2 (base_law 4 4 diff0 pool0_8)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower0_4 : Safe 4 4 0 diff0 pool0_4.
Proof. apply (proj2 (base_law 4 4 diff0 pool0_4)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower0_0 : Safe 4 4 1 diff0 Start.
Proof. apply (proj2 (choice_law 4 4 0 diff0 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower0_4|].
  destruct x as [|x];[exact lower0_8|].
  lia. Qed.
Theorem claim_0 : Minimum 4 4 2 diff0 view0.
Proof. exact (proj2 (positive_law 4 4 1 diff0 view0) (conj (proj1 (proj2 exhibit_0)) lower0_0)). Qed.
Theorem report_0 : Report 4 4 given0 2 0.
Proof. assert (checked : Indexing 4 forward0 inverse0).
  { intros b h. unfold ltN in h.
    do 4 (destruct b as [|b];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|split;reflexivity]]|]).
    lia. }
  assert (rest : Survivors 4 4 0 diff0).
  { intros j b hj hi hb. unfold ltN,leN,addN in hj,hi,hb.
    do 4 (destruct j as [|j];[lia|]).
    lia. }
  apply (issue_law 4 4 0 forward0 inverse0 given0 2 ltac:(unfold ltN,zero,addN;lia) checked).
  - exists view0. exact claim_0.
  - exact rest. Qed.
Theorem comparison_0 : Comparison 4 4 given0 2 0.
Proof. exact (CommonTerms.compare_law 4 4 given0 2 0 ltac:(unfold ltN,zero;lia) report_0). Qed.
