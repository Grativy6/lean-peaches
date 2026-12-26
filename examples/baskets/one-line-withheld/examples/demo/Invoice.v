From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames LineItems Shortest Withheld.
Lemma change_pool {t m k : nat} {d : Menu} {p q : Pool}
    (e : forall j,j<m -> p j=q j) (a : Safe t m k d p) : Safe t m k d q.
Proof. intro w. destruct (a w) as [j [[hj v] good]].
  exists j. split;[split;[assumption|]|assumption].
  unfold eqB. rewrite <- (e j hj). exact v. Qed.

Definition given0 (i b : nat) : bool := nth b (nth i [[false;true;false;false];[false;false;true;false];[false;false;false;true];[false;false;false;false]] []) false.
Definition diff0 : Menu := Public zero given0.
Theorem claim_0 : Whole 4 4 diff0.
Proof. exists 3. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 4 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff1 : Menu := Peak 4 zero given0.
Definition view1 (a : nat) : nat := nth a [0;1;2;3] 0.
Definition reply1 (a : nat) : nat := nth a [3;0;1;2] 0.
Definition slot1 (a : nat) : nat := nth a [1;2;3;0] 0.
Theorem exhibit_1 : both (deny (Whole 4 4 diff1)) (both (Exposes 4 4 4 diff1 view1)
    (allN (fun a => implies (ltN a 4)
      (both (ltN (view1 a) 4) (both (ltN (reply1 a) 4)
        (allN (fun b => implies (ltN b 4)
          (eqB (diff1 (reply1 a) (view1 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 4 4 4 diff1 view1).
  { intros x hx. unfold ltN in hx.
    exists (slot1 x).
    do 4 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 4 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 4 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool1_2 : Pool := After diff1 Start 1.
Definition pool1_6 : Pool := After diff1 pool1_2 2.
Definition pool1_14 : Pool := After diff1 pool1_6 3.
Lemma lower1_14 : Safe 4 4 0 diff1 pool1_14.
Proof. apply (proj2 (base_law 4 4 diff1 pool1_14)).
  exists 3. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower1_6 : Safe 4 4 1 diff1 pool1_6.
Proof. apply (proj2 (choice_law 4 4 0 diff1 pool1_6)).
  exists 2. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower1_14|].
  lia. Qed.
Lemma lower1_2 : Safe 4 4 2 diff1 pool1_2.
Proof. apply (proj2 (choice_law 4 4 1 diff1 pool1_2)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower1_6|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower1_0 : Safe 4 4 3 diff1 Start.
Proof. apply (proj2 (choice_law 4 4 2 diff1 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower1_2|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_1 : Minimum 4 4 4 diff1 view1.
Proof. exact (proj2 (positive_law 4 4 3 diff1 view1) (conj (proj1 (proj2 exhibit_1)) lower1_0)). Qed.
Theorem report_0 : both (MayMatch 4 4 zero given0) (allN (fun r => iffP (Possible 4 4 zero given0 r) (both (ltN zero r) (leN r 4)))).
Proof. split.
  - exact (proj2 (match_law 4 4 zero given0) claim_0).
  - destruct (interval_law 4 4 zero given0 ltac:(unfold ltN,zero;lia) ltac:(unfold ltN,zero;lia)) as [u [[w opt] span]].
    pose proof (unique_law _ _ _ _ _ _ _ opt claim_1) as e. unfold eqN in e. subst u. exact span. Qed.
