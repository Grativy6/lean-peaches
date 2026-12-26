From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames LineItems Shortest Withheld.
Lemma change_pool {t m k : nat} {d : Menu} {p q : Pool}
    (e : forall j,j<m -> p j=q j) (a : Safe t m k d p) : Safe t m k d q.
Proof. intro w. destruct (a w) as [j [[hj v] good]].
  exists j. split;[split;[assumption|]|assumption].
  unfold eqB. rewrite <- (e j hj). exact v. Qed.

Definition given0 (i b : nat) : bool := nth b (nth i [[false;true;false;false];[false;false;true;false];[false;false;false;true]] []) false.
Definition diff0 : Menu := Public zero given0.
Definition view0 (a : nat) : nat := nth a [1;2;3] 0.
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
Definition pool0_2 : Pool := After diff0 Start 1.
Definition pool0_6 : Pool := After diff0 pool0_2 2.
Lemma lower0_6 : Safe 4 3 0 diff0 pool0_6.
Proof. apply (proj2 (base_law 4 3 diff0 pool0_6)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower0_2 : Safe 4 3 1 diff0 pool0_2.
Proof. apply (proj2 (choice_law 4 3 0 diff0 pool0_2)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower0_6|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower0_0 : Safe 4 3 2 diff0 Start.
Proof. apply (proj2 (choice_law 4 3 1 diff0 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower0_2|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_0 : Minimum 4 3 3 diff0 view0.
Proof. exact (proj2 (positive_law 4 3 2 diff0 view0) (conj (proj1 (proj2 exhibit_0)) lower0_0)). Qed.

Definition diff1 : Menu := Peak 4 zero given0.
Definition view1 (a : nat) : nat := nth a [1;2;3] 0.
Definition reply1 (a : nat) : nat := nth a [0;1;2] 0.
Definition slot1 (a : nat) : nat := nth a [0;1;2] 0.
Theorem exhibit_1 : both (deny (Whole 4 3 diff1)) (both (Exposes 4 3 3 diff1 view1)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view1 a) 4) (both (ltN (reply1 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff1 (reply1 a) (view1 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 4 3 3 diff1 view1).
  { intros x hx. unfold ltN in hx.
    exists (slot1 x).
    do 3 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 3 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 3 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool1_2 : Pool := After diff1 Start 1.
Definition pool1_6 : Pool := After diff1 pool1_2 2.
Lemma lower1_6 : Safe 4 3 0 diff1 pool1_6.
Proof. apply (proj2 (base_law 4 3 diff1 pool1_6)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower1_2 : Safe 4 3 1 diff1 pool1_2.
Proof. apply (proj2 (choice_law 4 3 0 diff1 pool1_2)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower1_6|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower1_0 : Safe 4 3 2 diff1 Start.
Proof. apply (proj2 (choice_law 4 3 1 diff1 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower1_2|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_1 : Minimum 4 3 3 diff1 view1.
Proof. exact (proj2 (positive_law 4 3 2 diff1 view1) (conj (proj1 (proj2 exhibit_1)) lower1_0)). Qed.
Theorem report_0 : both (deny (MayMatch 4 3 zero given0)) (allN (fun r => iffP (Possible 4 3 zero given0 r) (both (ltN zero r) (leN r 3)))).
Proof. split.
  - intro h. apply (proj1 (match_law _ _ _ _) ) in h.
    assert (e : someN (Cost 4 3 (Public zero given0))) by (exists 3,view0;exact claim_0).
    exact (proj2 (find_law _ _ _) e h).
  - destruct (interval_law 4 3 zero given0 ltac:(unfold ltN,zero;lia) ltac:(unfold ltN,zero;lia)) as [u [[w opt] span]].
    pose proof (unique_law _ _ _ _ _ _ _ opt claim_1) as e. unfold eqN in e. subst u. exact span. Qed.
