From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames LineItems Shortest Withheld Redactions CommonTerms.
Lemma change_pool {t m k : nat} {d : Menu} {p q : Pool}
    (e : forall j,j<m -> p j=q j) (a : Safe t m k d p) : Safe t m k d q.
Proof. intro w. destruct (a w) as [j [[hj v] good]].
  exists j. split;[split;[assumption|]|assumption].
  unfold eqB. rewrite <- (e j hj). exact v. Qed.

Definition forward0 (a : nat) : nat := nth a [0;1;2] 0.
Definition inverse0 (a : nat) : nat := nth a [0;1;2] 0.
Definition given0 (i b : nat) : bool := nth b (nth i [[true;false;false];[false;true;false];[false;false;true]] []) false.
Definition diff0 : Menu := Pull forward0 given0.
Definition view0 (a : nat) : nat := nth a [0;1;2] 0.
Definition reply0 (a : nat) : nat := nth a [0;1;2] 0.
Definition slot0 (a : nat) : nat := nth a [0;1;2] 0.
Theorem exhibit_0 : both (deny (Whole 3 3 diff0)) (both (Exposes 3 3 3 diff0 view0)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view0 a) 3) (both (ltN (reply0 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff0 (reply0 a) (view0 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 3 3 3 diff0 view0).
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
Lemma lower0_3 : Safe 3 3 0 diff0 pool0_3.
Proof. apply (proj2 (base_law 3 3 diff0 pool0_3)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower0_1 : Safe 3 3 1 diff0 pool0_1.
Proof. apply (proj2 (choice_law 3 3 0 diff0 pool0_1)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower0_3|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower0_0 : Safe 3 3 2 diff0 Start.
Proof. apply (proj2 (choice_law 3 3 1 diff0 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower0_1|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_0 : Minimum 3 3 3 diff0 view0.
Proof. exact (proj2 (positive_law 3 3 2 diff0 view0) (conj (proj1 (proj2 exhibit_0)) lower0_0)). Qed.
Theorem report_0 : Report 3 3 given0 3 0.
Proof. assert (checked : Indexing 3 forward0 inverse0).
  { intros b h. unfold ltN in h.
    do 3 (destruct b as [|b];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|split;reflexivity]]|]).
    lia. }
  assert (rest : Survivors 3 3 0 diff0).
  { intros j b hj hi hb. unfold ltN,leN,addN in hj,hi,hb.
    do 3 (destruct j as [|j];[lia|]).
    lia. }
  apply (issue_law 3 3 0 forward0 inverse0 given0 3 ltac:(unfold ltN,zero,addN;lia) checked).
  - exists view0. exact claim_0.
  - exact rest. Qed.
Theorem comparison_0 : Comparison 3 3 given0 3 0.
Proof. exact (CommonTerms.compare_law 3 3 given0 3 0 ltac:(unfold ltN,zero;lia) report_0). Qed.
