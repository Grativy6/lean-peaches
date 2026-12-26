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

Definition diff1 (i b : nat) : bool := nth b (nth i [[true;false;false;false];[false;false;false;false];[false;false;true;false]] []) false.
Theorem claim_1 : Whole 4 3 diff1.
Proof. exists 1. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 4 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff2 (i b : nat) : bool := nth b (nth i [[true;true;false];[true;false;true]] []) false.
Definition view2 (a : nat) : nat := nth a [0] 0.
Definition reply2 (a : nat) : nat := nth a [0] 0.
Definition slot2 (a : nat) : nat := nth a [0;0] 0.
Theorem exhibit_2 : both (deny (Whole 3 2 diff2)) (both (Exposes 3 2 1 diff2 view2)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view2 a) 3) (both (ltN (reply2 a) 2)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff2 (reply2 a) (view2 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 3 2 1 diff2 view2).
  { intros x hx. unfold ltN in hx.
    exists (slot2 x).
    do 2 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 1 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 1 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Lemma lower2_0 : Safe 3 2 0 diff2 Start.
Proof. apply (proj2 (base_law 3 2 diff2 Start)).
  exists 0. split;[unfold ltN;lia|reflexivity]. Qed.
Theorem claim_2 : Minimum 3 2 1 diff2 view2.
Proof. exact (proj2 (positive_law 3 2 0 diff2 view2) (conj (proj1 (proj2 exhibit_2)) lower2_0)). Qed.

Definition diff3 (i b : nat) : bool := nth b (nth i [[true;true;false];[true;false;true];[false;true;true]] []) false.
Definition view3 (a : nat) : nat := nth a [0;1] 0.
Definition reply3 (a : nat) : nat := nth a [1;2] 0.
Definition slot3 (a : nat) : nat := nth a [0;0;1] 0.
Theorem exhibit_3 : both (deny (Whole 3 3 diff3)) (both (Exposes 3 3 2 diff3 view3)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view3 a) 3) (both (ltN (reply3 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff3 (reply3 a) (view3 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 3 3 2 diff3 view3).
  { intros x hx. unfold ltN in hx.
    exists (slot3 x).
    do 3 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool3_1 : Pool := After diff3 Start 0.
Definition pool3_2 : Pool := After diff3 Start 1.
Lemma lower3_2 : Safe 3 3 0 diff3 pool3_2.
Proof. apply (proj2 (base_law 3 3 diff3 pool3_2)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower3_1 : Safe 3 3 0 diff3 pool3_1.
Proof. apply (proj2 (base_law 3 3 diff3 pool3_1)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower3_0 : Safe 3 3 1 diff3 Start.
Proof. apply (proj2 (choice_law 3 3 0 diff3 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower3_1|].
  destruct x as [|x];[exact lower3_2|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_3 : Minimum 3 3 2 diff3 view3.
Proof. exact (proj2 (positive_law 3 3 1 diff3 view3) (conj (proj1 (proj2 exhibit_3)) lower3_0)). Qed.

Definition diff4 (i b : nat) : bool := nth b (nth i [[true;true;false;false];[false;false;true;false];[false;false;false;true]] []) false.
Definition view4 (a : nat) : nat := nth a [0;2;3] 0.
Definition reply4 (a : nat) : nat := nth a [0;1;2] 0.
Definition slot4 (a : nat) : nat := nth a [0;1;2] 0.
Theorem exhibit_4 : both (deny (Whole 4 3 diff4)) (both (Exposes 4 3 3 diff4 view4)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view4 a) 4) (both (ltN (reply4 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff4 (reply4 a) (view4 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 4 3 3 diff4 view4).
  { intros x hx. unfold ltN in hx.
    exists (slot4 x).
    do 3 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 3 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 3 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool4_1 : Pool := After diff4 Start 0.
Definition pool4_2 : Pool := After diff4 Start 1.
Definition pool4_5 : Pool := After diff4 pool4_1 2.
Definition pool4_6 : Pool := After diff4 pool4_2 2.
Lemma lower4_6 : Safe 4 3 0 diff4 pool4_6.
Proof. apply (proj2 (base_law 4 3 diff4 pool4_6)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower4_5 : Safe 4 3 0 diff4 pool4_5.
Proof. apply (proj2 (base_law 4 3 diff4 pool4_5)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower4_2 : Safe 4 3 1 diff4 pool4_2.
Proof. apply (proj2 (choice_law 4 3 0 diff4 pool4_2)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower4_6|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower4_1 : Safe 4 3 1 diff4 pool4_1.
Proof. apply (proj2 (choice_law 4 3 0 diff4 pool4_1)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower4_5|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower4_0 : Safe 4 3 2 diff4 Start.
Proof. apply (proj2 (choice_law 4 3 1 diff4 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower4_1|].
  destruct x as [|x];[exact lower4_2|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_4 : Minimum 4 3 3 diff4 view4.
Proof. exact (proj2 (positive_law 4 3 2 diff4 view4) (conj (proj1 (proj2 exhibit_4)) lower4_0)). Qed.

Definition diff5 (i b : nat) : bool := nth b (nth i [] []) false.
Definition view5 (a : nat) : nat := nth a [] 0.
Definition reply5 (a : nat) : nat := nth a [] 0.
Definition slot5 (a : nat) : nat := nth a [] 0.
Theorem exhibit_5 : both (deny (Whole 0 0 diff5)) (both (Exposes 0 0 0 diff5 view5)
    (allN (fun a => implies (ltN a 0)
      (both (ltN (view5 a) 0) (both (ltN (reply5 a) 0)
        (allN (fun b => implies (ltN b 0)
          (eqB (diff5 (reply5 a) (view5 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 0 0 0 diff5 view5).
  { intros x hx. unfold ltN in hx.
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    lia. Qed.
Theorem claim_5 : Minimum 0 0 0 diff5 view5.
Proof. exact (proj2 (empty_law 0 0 diff5 view5) eq_refl). Qed.

Definition diff6 (i b : nat) : bool := nth b (nth i [[]] []) false.
Theorem claim_6 : Whole 0 1 diff6.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  lia. Qed.

Definition diff7 (i b : nat) : bool := nth b (nth i [] []) false.
Definition view7 (a : nat) : nat := nth a [] 0.
Definition reply7 (a : nat) : nat := nth a [] 0.
Definition slot7 (a : nat) : nat := nth a [] 0.
Theorem exhibit_7 : both (deny (Whole 3 0 diff7)) (both (Exposes 3 0 0 diff7 view7)
    (allN (fun a => implies (ltN a 0)
      (both (ltN (view7 a) 3) (both (ltN (reply7 a) 0)
        (allN (fun b => implies (ltN b 0)
          (eqB (diff7 (reply7 a) (view7 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 3 0 0 diff7 view7).
  { intros x hx. unfold ltN in hx.
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    lia. Qed.
Theorem claim_7 : Minimum 3 0 0 diff7 view7.
Proof. exact (proj2 (empty_law 3 0 diff7 view7) eq_refl). Qed.

Definition diff8 (i b : nat) : bool := nth b (nth i [[false;false];[false;false]] []) false.
Theorem claim_8 : Whole 2 2 diff8.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 2 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff9 (i b : nat) : bool := nth b (nth i [[true;true];[true;true]] []) false.
Definition view9 (a : nat) : nat := nth a [0] 0.
Definition reply9 (a : nat) : nat := nth a [0] 0.
Definition slot9 (a : nat) : nat := nth a [0;0] 0.
Theorem exhibit_9 : both (deny (Whole 2 2 diff9)) (both (Exposes 2 2 1 diff9 view9)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view9 a) 2) (both (ltN (reply9 a) 2)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff9 (reply9 a) (view9 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 2 2 1 diff9 view9).
  { intros x hx. unfold ltN in hx.
    exists (slot9 x).
    do 2 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 1 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 1 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Lemma lower9_0 : Safe 2 2 0 diff9 Start.
Proof. apply (proj2 (base_law 2 2 diff9 Start)).
  exists 0. split;[unfold ltN;lia|reflexivity]. Qed.
Theorem claim_9 : Minimum 2 2 1 diff9 view9.
Proof. exact (proj2 (positive_law 2 2 0 diff9 view9) (conj (proj1 (proj2 exhibit_9)) lower9_0)). Qed.

Definition diff10 (i b : nat) : bool := nth b (nth i [[true;true;false];[false;true;false];[true;false;false];[false;false;true]] []) false.
Definition view10 (a : nat) : nat := nth a [0;1;2] 0.
Definition reply10 (a : nat) : nat := nth a [2;1;3] 0.
Definition slot10 (a : nat) : nat := nth a [0;1;0;2] 0.
Theorem exhibit_10 : both (deny (Whole 3 4 diff10)) (both (Exposes 3 4 3 diff10 view10)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view10 a) 3) (both (ltN (reply10 a) 4)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff10 (reply10 a) (view10 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 3 4 3 diff10 view10).
  { intros x hx. unfold ltN in hx.
    exists (slot10 x).
    do 4 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 3 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 3 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool10_1 : Pool := After diff10 Start 0.
Definition pool10_2 : Pool := After diff10 Start 1.
Definition pool10_3 : Pool := After diff10 pool10_2 0.
Lemma lower10_3 : Safe 3 4 0 diff10 pool10_3.
Proof. apply (proj2 (base_law 3 4 diff10 pool10_3)).
  exists 3. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower10_2 : Safe 3 4 1 diff10 pool10_2.
Proof. apply (proj2 (choice_law 3 4 0 diff10 pool10_2)).
  exists 2. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower10_3|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower10_1 : Safe 3 4 1 diff10 pool10_1.
Proof. apply (proj2 (choice_law 3 4 0 diff10 pool10_1)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x].
  { refine (change_pool _ lower10_3). intros b hb.
    do 4 (destruct b as [|b];[reflexivity|]).
    lia. }
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower10_0 : Safe 3 4 2 diff10 Start.
Proof. apply (proj2 (choice_law 3 4 1 diff10 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower10_1|].
  destruct x as [|x];[exact lower10_2|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_10 : Minimum 3 4 3 diff10 view10.
Proof. exact (proj2 (positive_law 3 4 2 diff10 view10) (conj (proj1 (proj2 exhibit_10)) lower10_0)). Qed.

Definition diff11 (i b : nat) : bool := nth b (nth i [[true;true;false;false];[false;true;true;false];[false;false;true;true];[true;false;false;true]] []) false.
Definition view11 (a : nat) : nat := nth a [0;2] 0.
Definition reply11 (a : nat) : nat := nth a [0;1] 0.
Definition slot11 (a : nat) : nat := nth a [0;1;1;0] 0.
Theorem exhibit_11 : both (deny (Whole 4 4 diff11)) (both (Exposes 4 4 2 diff11 view11)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view11 a) 4) (both (ltN (reply11 a) 4)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff11 (reply11 a) (view11 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 4 4 2 diff11 view11).
  { intros x hx. unfold ltN in hx.
    exists (slot11 x).
    do 4 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool11_1 : Pool := After diff11 Start 0.
Definition pool11_2 : Pool := After diff11 Start 1.
Lemma lower11_2 : Safe 4 4 0 diff11 pool11_2.
Proof. apply (proj2 (base_law 4 4 diff11 pool11_2)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower11_1 : Safe 4 4 0 diff11 pool11_1.
Proof. apply (proj2 (base_law 4 4 diff11 pool11_1)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower11_0 : Safe 4 4 1 diff11 Start.
Proof. apply (proj2 (choice_law 4 4 0 diff11 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower11_1|].
  destruct x as [|x];[exact lower11_2|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_11 : Minimum 4 4 2 diff11 view11.
Proof. exact (proj2 (positive_law 4 4 1 diff11 view11) (conj (proj1 (proj2 exhibit_11)) lower11_0)). Qed.

Definition diff12 (i b : nat) : bool := nth b (nth i [[true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]] []) false.
Definition view12 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Definition reply12 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Definition slot12 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Theorem exhibit_12 : both (deny (Whole 17 17 diff12)) (both (Exposes 17 17 17 diff12 view12)
    (allN (fun a => implies (ltN a 17)
      (both (ltN (view12 a) 17) (both (ltN (reply12 a) 17)
        (allN (fun b => implies (ltN b 17)
          (eqB (diff12 (reply12 a) (view12 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 17 17 17 diff12 view12).
  { intros x hx. unfold ltN in hx.
    exists (slot12 x).
    do 17 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 17 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 17 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool12_1 : Pool := After diff12 Start 0.
Definition pool12_3 : Pool := After diff12 pool12_1 1.
Definition pool12_7 : Pool := After diff12 pool12_3 2.
Definition pool12_15 : Pool := After diff12 pool12_7 3.
Definition pool12_31 : Pool := After diff12 pool12_15 4.
Definition pool12_63 : Pool := After diff12 pool12_31 5.
Definition pool12_127 : Pool := After diff12 pool12_63 6.
Definition pool12_255 : Pool := After diff12 pool12_127 7.
Definition pool12_511 : Pool := After diff12 pool12_255 8.
Definition pool12_1023 : Pool := After diff12 pool12_511 9.
Definition pool12_2047 : Pool := After diff12 pool12_1023 10.
Definition pool12_4095 : Pool := After diff12 pool12_2047 11.
Definition pool12_8191 : Pool := After diff12 pool12_4095 12.
Definition pool12_16383 : Pool := After diff12 pool12_8191 13.
Definition pool12_32767 : Pool := After diff12 pool12_16383 14.
Definition pool12_65535 : Pool := After diff12 pool12_32767 15.
Lemma lower12_65535 : Safe 17 17 0 diff12 pool12_65535.
Proof. apply (proj2 (base_law 17 17 diff12 pool12_65535)).
  exists 16. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower12_32767 : Safe 17 17 1 diff12 pool12_32767.
Proof. apply (proj2 (choice_law 17 17 0 diff12 pool12_32767)).
  exists 15. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_65535|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_16383 : Safe 17 17 2 diff12 pool12_16383.
Proof. apply (proj2 (choice_law 17 17 1 diff12 pool12_16383)).
  exists 14. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_32767|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_8191 : Safe 17 17 3 diff12 pool12_8191.
Proof. apply (proj2 (choice_law 17 17 2 diff12 pool12_8191)).
  exists 13. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_16383|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_4095 : Safe 17 17 4 diff12 pool12_4095.
Proof. apply (proj2 (choice_law 17 17 3 diff12 pool12_4095)).
  exists 12. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_8191|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_2047 : Safe 17 17 5 diff12 pool12_2047.
Proof. apply (proj2 (choice_law 17 17 4 diff12 pool12_2047)).
  exists 11. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_4095|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_1023 : Safe 17 17 6 diff12 pool12_1023.
Proof. apply (proj2 (choice_law 17 17 5 diff12 pool12_1023)).
  exists 10. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_2047|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_511 : Safe 17 17 7 diff12 pool12_511.
Proof. apply (proj2 (choice_law 17 17 6 diff12 pool12_511)).
  exists 9. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_1023|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_255 : Safe 17 17 8 diff12 pool12_255.
Proof. apply (proj2 (choice_law 17 17 7 diff12 pool12_255)).
  exists 8. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_511|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_127 : Safe 17 17 9 diff12 pool12_127.
Proof. apply (proj2 (choice_law 17 17 8 diff12 pool12_127)).
  exists 7. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_255|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_63 : Safe 17 17 10 diff12 pool12_63.
Proof. apply (proj2 (choice_law 17 17 9 diff12 pool12_63)).
  exists 6. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_127|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_31 : Safe 17 17 11 diff12 pool12_31.
Proof. apply (proj2 (choice_law 17 17 10 diff12 pool12_31)).
  exists 5. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_63|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_15 : Safe 17 17 12 diff12 pool12_15.
Proof. apply (proj2 (choice_law 17 17 11 diff12 pool12_15)).
  exists 4. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_31|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_7 : Safe 17 17 13 diff12 pool12_7.
Proof. apply (proj2 (choice_law 17 17 12 diff12 pool12_7)).
  exists 3. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_15|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_3 : Safe 17 17 14 diff12 pool12_3.
Proof. apply (proj2 (choice_law 17 17 13 diff12 pool12_3)).
  exists 2. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_7|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_1 : Safe 17 17 15 diff12 pool12_1.
Proof. apply (proj2 (choice_law 17 17 14 diff12 pool12_1)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower12_3|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower12_0 : Safe 17 17 16 diff12 Start.
Proof. apply (proj2 (choice_law 17 17 15 diff12 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower12_1|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_12 : Minimum 17 17 17 diff12 view12.
Proof. exact (proj2 (positive_law 17 17 16 diff12 view12) (conj (proj1 (proj2 exhibit_12)) lower12_0)). Qed.
