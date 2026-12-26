From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames LineItems Shortest Withheld Redactions.
Lemma change_pool {t m k : nat} {d : Menu} {p q : Pool}
    (e : forall j,j<m -> p j=q j) (a : Safe t m k d p) : Safe t m k d q.
Proof. intro w. destruct (a w) as [j [[hj v] good]].
  exists j. split;[split;[assumption|]|assumption].
  unfold eqB. rewrite <- (e j hj). exact v. Qed.

Definition forward0 (a : nat) : nat := nth a [0;2;1;3] 0.
Definition inverse0 (a : nat) : nat := nth a [0;2;1;3] 0.
Definition given0 (i b : nat) : bool := nth b (nth i [[true;false];[false;false];[false;true];[false;false]] []) false.
Definition diff0 : Menu := Pull forward0 given0.
Definition view0 (a : nat) : nat := nth a [0;1] 0.
Definition reply0 (a : nat) : nat := nth a [0;1] 0.
Definition slot0 (a : nat) : nat := nth a [0;1] 0.
Theorem exhibit_0 : both (deny (Whole 2 2 diff0)) (both (Exposes 2 2 2 diff0 view0)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view0 a) 2) (both (ltN (reply0 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff0 (reply0 a) (view0 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 2 2 2 diff0 view0).
  { intros x hx. unfold ltN in hx.
    exists (slot0 x).
    do 2 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool0_1 : Pool := After diff0 Start 0.
Lemma lower0_1 : Safe 2 2 0 diff0 pool0_1.
Proof. apply (proj2 (base_law 2 2 diff0 pool0_1)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower0_0 : Safe 2 2 1 diff0 Start.
Proof. apply (proj2 (choice_law 2 2 0 diff0 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower0_1|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_0 : Minimum 2 2 2 diff0 view0.
Proof. exact (proj2 (positive_law 2 2 1 diff0 view0) (conj (proj1 (proj2 exhibit_0)) lower0_0)). Qed.
Theorem report_0 : Report 2 4 given0 2 2.
Proof. assert (checked : Indexing 4 forward0 inverse0).
  { intros b h. unfold ltN in h.
    do 4 (destruct b as [|b];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|split;reflexivity]]|]).
    lia. }
  assert (rest : Survivors 2 2 2 diff0).
  { intros j b hj hi hb. unfold ltN,leN,addN in hj,hi,hb.
    do 2 (destruct j as [|j];[lia|]).
    do 2 (destruct j as [|j];[do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. }
  apply (issue_law 2 2 2 forward0 inverse0 given0 2 ltac:(unfold ltN,zero,addN;lia) checked).
  - exists view0. exact claim_0.
  - exact rest. Qed.

Definition forward1 (a : nat) : nat := nth a [0;1] 0.
Definition inverse1 (a : nat) : nat := nth a [0;1] 0.
Definition given1 (i b : nat) : bool := nth b (nth i [[true;false];[false;true]] []) false.
Definition diff1 : Menu := Pull forward1 given1.
Definition view1 (a : nat) : nat := nth a [0;1] 0.
Definition reply1 (a : nat) : nat := nth a [0;1] 0.
Definition slot1 (a : nat) : nat := nth a [0;1] 0.
Theorem exhibit_1 : both (deny (Whole 2 2 diff1)) (both (Exposes 2 2 2 diff1 view1)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view1 a) 2) (both (ltN (reply1 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff1 (reply1 a) (view1 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 2 2 2 diff1 view1).
  { intros x hx. unfold ltN in hx.
    exists (slot1 x).
    do 2 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool1_1 : Pool := After diff1 Start 0.
Lemma lower1_1 : Safe 2 2 0 diff1 pool1_1.
Proof. apply (proj2 (base_law 2 2 diff1 pool1_1)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower1_0 : Safe 2 2 1 diff1 Start.
Proof. apply (proj2 (choice_law 2 2 0 diff1 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower1_1|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_1 : Minimum 2 2 2 diff1 view1.
Proof. exact (proj2 (positive_law 2 2 1 diff1 view1) (conj (proj1 (proj2 exhibit_1)) lower1_0)). Qed.
Theorem report_1 : Report 2 2 given1 2 0.
Proof. assert (checked : Indexing 2 forward1 inverse1).
  { intros b h. unfold ltN in h.
    do 2 (destruct b as [|b];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|split;reflexivity]]|]).
    lia. }
  assert (rest : Survivors 2 2 0 diff1).
  { intros j b hj hi hb. unfold ltN,leN,addN in hj,hi,hb.
    do 2 (destruct j as [|j];[lia|]).
    lia. }
  apply (issue_law 2 2 0 forward1 inverse1 given1 2 ltac:(unfold ltN,zero,addN;lia) checked).
  - exists view1. exact claim_1.
  - exact rest. Qed.

Definition forward2 (a : nat) : nat := nth a [0;1] 0.
Definition inverse2 (a : nat) : nat := nth a [0;1] 0.
Definition given2 (i b : nat) : bool := nth b (nth i [[];[]] []) false.
Definition diff2 : Menu := Pull forward2 given2.
Definition view2 (a : nat) : nat := nth a [] 0.
Definition reply2 (a : nat) : nat := nth a [] 0.
Definition slot2 (a : nat) : nat := nth a [] 0.
Theorem exhibit_2 : both (deny (Whole 0 0 diff2)) (both (Exposes 0 0 0 diff2 view2)
    (allN (fun a => implies (ltN a 0)
      (both (ltN (view2 a) 0) (both (ltN (reply2 a) 0)
        (allN (fun b => implies (ltN b 0)
          (eqB (diff2 (reply2 a) (view2 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 0 0 0 diff2 view2).
  { intros x hx. unfold ltN in hx.
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    lia. Qed.
Theorem claim_2 : Minimum 0 0 0 diff2 view2.
Proof. exact (proj2 (Shortest.empty_law 0 0 diff2 view2) eq_refl). Qed.
Theorem report_2 : Report 0 2 given2 0 2.
Proof. assert (checked : Indexing 2 forward2 inverse2).
  { intros b h. unfold ltN in h.
    do 2 (destruct b as [|b];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|split;reflexivity]]|]).
    lia. }
  assert (rest : Survivors 0 0 2 diff2).
  { intros j b hj hi hb. unfold ltN,leN,addN in hj,hi,hb.
    lia. }
  apply (issue_law 0 0 2 forward2 inverse2 given2 0 ltac:(unfold ltN,zero,addN;lia) checked).
  - exists view2. exact claim_2.
  - exact rest. Qed.

Definition forward3 (a : nat) : nat := nth a [0;1;2] 0.
Definition inverse3 (a : nat) : nat := nth a [0;1;2] 0.
Definition given3 (i b : nat) : bool := nth b (nth i [[false;false;false];[false;false;false];[false;false;false]] []) false.
Definition diff3 : Menu := Pull forward3 given3.
Definition view3 (a : nat) : nat := nth a [] 0.
Definition reply3 (a : nat) : nat := nth a [] 0.
Definition slot3 (a : nat) : nat := nth a [] 0.
Theorem exhibit_3 : both (deny (Whole 3 0 diff3)) (both (Exposes 3 0 0 diff3 view3)
    (allN (fun a => implies (ltN a 0)
      (both (ltN (view3 a) 3) (both (ltN (reply3 a) 0)
        (allN (fun b => implies (ltN b 0)
          (eqB (diff3 (reply3 a) (view3 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 3 0 0 diff3 view3).
  { intros x hx. unfold ltN in hx.
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    lia. Qed.
Theorem claim_3 : Minimum 3 0 0 diff3 view3.
Proof. exact (proj2 (Shortest.empty_law 3 0 diff3 view3) eq_refl). Qed.
Theorem report_3 : Report 3 3 given3 0 3.
Proof. assert (checked : Indexing 3 forward3 inverse3).
  { intros b h. unfold ltN in h.
    do 3 (destruct b as [|b];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|split;reflexivity]]|]).
    lia. }
  assert (rest : Survivors 3 0 3 diff3).
  { intros j b hj hi hb. unfold ltN,leN,addN in hj,hi,hb.
    do 3 (destruct j as [|j];[do 3 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. }
  apply (issue_law 3 0 3 forward3 inverse3 given3 0 ltac:(unfold ltN,zero,addN;lia) checked).
  - exists view3. exact claim_3.
  - exact rest. Qed.

Definition forward4 (a : nat) : nat := nth a [0;1;2;3] 0.
Definition inverse4 (a : nat) : nat := nth a [0;1;2;3] 0.
Definition given4 (i b : nat) : bool := nth b (nth i [[true;true;false];[true;false;true];[false;true;true];[false;false;false]] []) false.
Definition diff4 : Menu := Pull forward4 given4.
Definition view4 (a : nat) : nat := nth a [0;1] 0.
Definition reply4 (a : nat) : nat := nth a [1;2] 0.
Definition slot4 (a : nat) : nat := nth a [0;0;1] 0.
Theorem exhibit_4 : both (deny (Whole 3 3 diff4)) (both (Exposes 3 3 2 diff4 view4)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view4 a) 3) (both (ltN (reply4 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff4 (reply4 a) (view4 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 3 3 2 diff4 view4).
  { intros x hx. unfold ltN in hx.
    exists (slot4 x).
    do 3 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool4_1 : Pool := After diff4 Start 0.
Definition pool4_2 : Pool := After diff4 Start 1.
Lemma lower4_2 : Safe 3 3 0 diff4 pool4_2.
Proof. apply (proj2 (base_law 3 3 diff4 pool4_2)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower4_1 : Safe 3 3 0 diff4 pool4_1.
Proof. apply (proj2 (base_law 3 3 diff4 pool4_1)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower4_0 : Safe 3 3 1 diff4 Start.
Proof. apply (proj2 (choice_law 3 3 0 diff4 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower4_1|].
  destruct x as [|x];[exact lower4_2|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_4 : Minimum 3 3 2 diff4 view4.
Proof. exact (proj2 (positive_law 3 3 1 diff4 view4) (conj (proj1 (proj2 exhibit_4)) lower4_0)). Qed.
Theorem report_4 : Report 3 4 given4 2 1.
Proof. assert (checked : Indexing 4 forward4 inverse4).
  { intros b h. unfold ltN in h.
    do 4 (destruct b as [|b];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|split;reflexivity]]|]).
    lia. }
  assert (rest : Survivors 3 3 1 diff4).
  { intros j b hj hi hb. unfold ltN,leN,addN in hj,hi,hb.
    do 3 (destruct j as [|j];[lia|]).
    do 1 (destruct j as [|j];[do 3 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. }
  apply (issue_law 3 3 1 forward4 inverse4 given4 2 ltac:(unfold ltN,zero,addN;lia) checked).
  - exists view4. exact claim_4.
  - exact rest. Qed.

Definition forward5 (a : nat) : nat := nth a [1;2;4;0;3] 0.
Definition inverse5 (a : nat) : nat := nth a [3;0;1;4;2] 0.
Definition given5 (i b : nat) : bool := nth b (nth i [[false;false;false;false];[false;false;true;true];[false;false;false;true];[false;false;false;false];[false;false;true;false]] []) false.
Definition diff5 : Menu := Pull forward5 given5.
Definition view5 (a : nat) : nat := nth a [2;3] 0.
Definition reply5 (a : nat) : nat := nth a [2;1] 0.
Definition slot5 (a : nat) : nat := nth a [0;1;0] 0.
Theorem exhibit_5 : both (deny (Whole 4 3 diff5)) (both (Exposes 4 3 2 diff5 view5)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view5 a) 4) (both (ltN (reply5 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff5 (reply5 a) (view5 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 4 3 2 diff5 view5).
  { intros x hx. unfold ltN in hx.
    exists (slot5 x).
    do 3 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool5_4 : Pool := After diff5 Start 2.
Definition pool5_8 : Pool := After diff5 Start 3.
Lemma lower5_8 : Safe 4 3 0 diff5 pool5_8.
Proof. apply (proj2 (base_law 4 3 diff5 pool5_8)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower5_4 : Safe 4 3 0 diff5 pool5_4.
Proof. apply (proj2 (base_law 4 3 diff5 pool5_4)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower5_0 : Safe 4 3 1 diff5 Start.
Proof. apply (proj2 (choice_law 4 3 0 diff5 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower5_4|].
  destruct x as [|x];[exact lower5_8|].
  lia. Qed.
Theorem claim_5 : Minimum 4 3 2 diff5 view5.
Proof. exact (proj2 (positive_law 4 3 1 diff5 view5) (conj (proj1 (proj2 exhibit_5)) lower5_0)). Qed.
Theorem report_5 : Report 4 5 given5 2 2.
Proof. assert (checked : Indexing 5 forward5 inverse5).
  { intros b h. unfold ltN in h.
    do 5 (destruct b as [|b];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|split;reflexivity]]|]).
    lia. }
  assert (rest : Survivors 4 3 2 diff5).
  { intros j b hj hi hb. unfold ltN,leN,addN in hj,hi,hb.
    do 3 (destruct j as [|j];[lia|]).
    do 2 (destruct j as [|j];[do 4 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. }
  apply (issue_law 4 3 2 forward5 inverse5 given5 2 ltac:(unfold ltN,zero,addN;lia) checked).
  - exists view5. exact claim_5.
  - exact rest. Qed.

Definition forward6 (a : nat) : nat := nth a [0] 0.
Definition inverse6 (a : nat) : nat := nth a [0] 0.
Definition given6 (i b : nat) : bool := nth b (nth i [[false;false;true]] []) false.
Definition diff6 : Menu := Pull forward6 given6.
Definition view6 (a : nat) : nat := nth a [2] 0.
Definition reply6 (a : nat) : nat := nth a [0] 0.
Definition slot6 (a : nat) : nat := nth a [0] 0.
Theorem exhibit_6 : both (deny (Whole 3 1 diff6)) (both (Exposes 3 1 1 diff6 view6)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view6 a) 3) (both (ltN (reply6 a) 1)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff6 (reply6 a) (view6 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 3 1 1 diff6 view6).
  { intros x hx. unfold ltN in hx.
    exists (slot6 x).
    do 1 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 1 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 1 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Lemma lower6_0 : Safe 3 1 0 diff6 Start.
Proof. apply (proj2 (base_law 3 1 diff6 Start)).
  exists 0. split;[unfold ltN;lia|reflexivity]. Qed.
Theorem claim_6 : Minimum 3 1 1 diff6 view6.
Proof. exact (proj2 (positive_law 3 1 0 diff6 view6) (conj (proj1 (proj2 exhibit_6)) lower6_0)). Qed.
Theorem report_6 : Report 3 1 given6 1 0.
Proof. assert (checked : Indexing 1 forward6 inverse6).
  { intros b h. unfold ltN in h.
    do 1 (destruct b as [|b];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|split;reflexivity]]|]).
    lia. }
  assert (rest : Survivors 3 1 0 diff6).
  { intros j b hj hi hb. unfold ltN,leN,addN in hj,hi,hb.
    do 1 (destruct j as [|j];[lia|]).
    lia. }
  apply (issue_law 3 1 0 forward6 inverse6 given6 1 ltac:(unfold ltN,zero,addN;lia) checked).
  - exists view6. exact claim_6.
  - exact rest. Qed.

Definition forward7 (a : nat) : nat := nth a [2;3;0;1;4] 0.
Definition inverse7 (a : nat) : nat := nth a [2;3;0;1;4] 0.
Definition given7 (i b : nat) : bool := nth b (nth i [[false;false];[false;false];[true;false];[false;true];[false;false]] []) false.
Definition diff7 : Menu := Pull forward7 given7.
Definition view7 (a : nat) : nat := nth a [0;1] 0.
Definition reply7 (a : nat) : nat := nth a [0;1] 0.
Definition slot7 (a : nat) : nat := nth a [0;1] 0.
Theorem exhibit_7 : both (deny (Whole 2 2 diff7)) (both (Exposes 2 2 2 diff7 view7)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view7 a) 2) (both (ltN (reply7 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff7 (reply7 a) (view7 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 2 2 2 diff7 view7).
  { intros x hx. unfold ltN in hx.
    exists (slot7 x).
    do 2 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool7_1 : Pool := After diff7 Start 0.
Lemma lower7_1 : Safe 2 2 0 diff7 pool7_1.
Proof. apply (proj2 (base_law 2 2 diff7 pool7_1)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower7_0 : Safe 2 2 1 diff7 Start.
Proof. apply (proj2 (choice_law 2 2 0 diff7 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower7_1|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_7 : Minimum 2 2 2 diff7 view7.
Proof. exact (proj2 (positive_law 2 2 1 diff7 view7) (conj (proj1 (proj2 exhibit_7)) lower7_0)). Qed.
Theorem report_7 : Report 2 5 given7 2 3.
Proof. assert (checked : Indexing 5 forward7 inverse7).
  { intros b h. unfold ltN in h.
    do 5 (destruct b as [|b];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|split;reflexivity]]|]).
    lia. }
  assert (rest : Survivors 2 2 3 diff7).
  { intros j b hj hi hb. unfold ltN,leN,addN in hj,hi,hb.
    do 2 (destruct j as [|j];[lia|]).
    do 3 (destruct j as [|j];[do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. }
  apply (issue_law 2 2 3 forward7 inverse7 given7 2 ltac:(unfold ltN,zero,addN;lia) checked).
  - exists view7. exact claim_7.
  - exact rest. Qed.

Definition forward8 (a : nat) : nat := nth a [1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;0;18] 0.
Definition inverse8 (a : nat) : nat := nth a [17;0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;18] 0.
Definition given8 (i b : nat) : bool := nth b (nth i [[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]] []) false.
Definition diff8 : Menu := Pull forward8 given8.
Definition view8 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Definition reply8 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Definition slot8 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Theorem exhibit_8 : both (deny (Whole 17 17 diff8)) (both (Exposes 17 17 17 diff8 view8)
    (allN (fun a => implies (ltN a 17)
      (both (ltN (view8 a) 17) (both (ltN (reply8 a) 17)
        (allN (fun b => implies (ltN b 17)
          (eqB (diff8 (reply8 a) (view8 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 17 17 17 diff8 view8).
  { intros x hx. unfold ltN in hx.
    exists (slot8 x).
    do 17 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 17 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 17 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool8_1 : Pool := After diff8 Start 0.
Definition pool8_3 : Pool := After diff8 pool8_1 1.
Definition pool8_7 : Pool := After diff8 pool8_3 2.
Definition pool8_15 : Pool := After diff8 pool8_7 3.
Definition pool8_31 : Pool := After diff8 pool8_15 4.
Definition pool8_63 : Pool := After diff8 pool8_31 5.
Definition pool8_127 : Pool := After diff8 pool8_63 6.
Definition pool8_255 : Pool := After diff8 pool8_127 7.
Definition pool8_511 : Pool := After diff8 pool8_255 8.
Definition pool8_1023 : Pool := After diff8 pool8_511 9.
Definition pool8_2047 : Pool := After diff8 pool8_1023 10.
Definition pool8_4095 : Pool := After diff8 pool8_2047 11.
Definition pool8_8191 : Pool := After diff8 pool8_4095 12.
Definition pool8_16383 : Pool := After diff8 pool8_8191 13.
Definition pool8_32767 : Pool := After diff8 pool8_16383 14.
Definition pool8_65535 : Pool := After diff8 pool8_32767 15.
Lemma lower8_65535 : Safe 17 17 0 diff8 pool8_65535.
Proof. apply (proj2 (base_law 17 17 diff8 pool8_65535)).
  exists 16. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower8_32767 : Safe 17 17 1 diff8 pool8_32767.
Proof. apply (proj2 (choice_law 17 17 0 diff8 pool8_32767)).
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
  destruct x as [|x];[exact lower8_65535|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower8_16383 : Safe 17 17 2 diff8 pool8_16383.
Proof. apply (proj2 (choice_law 17 17 1 diff8 pool8_16383)).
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
  destruct x as [|x];[exact lower8_32767|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower8_8191 : Safe 17 17 3 diff8 pool8_8191.
Proof. apply (proj2 (choice_law 17 17 2 diff8 pool8_8191)).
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
  destruct x as [|x];[exact lower8_16383|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower8_4095 : Safe 17 17 4 diff8 pool8_4095.
Proof. apply (proj2 (choice_law 17 17 3 diff8 pool8_4095)).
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
  destruct x as [|x];[exact lower8_8191|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower8_2047 : Safe 17 17 5 diff8 pool8_2047.
Proof. apply (proj2 (choice_law 17 17 4 diff8 pool8_2047)).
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
  destruct x as [|x];[exact lower8_4095|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower8_1023 : Safe 17 17 6 diff8 pool8_1023.
Proof. apply (proj2 (choice_law 17 17 5 diff8 pool8_1023)).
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
  destruct x as [|x];[exact lower8_2047|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower8_511 : Safe 17 17 7 diff8 pool8_511.
Proof. apply (proj2 (choice_law 17 17 6 diff8 pool8_511)).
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
  destruct x as [|x];[exact lower8_1023|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower8_255 : Safe 17 17 8 diff8 pool8_255.
Proof. apply (proj2 (choice_law 17 17 7 diff8 pool8_255)).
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
  destruct x as [|x];[exact lower8_511|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower8_127 : Safe 17 17 9 diff8 pool8_127.
Proof. apply (proj2 (choice_law 17 17 8 diff8 pool8_127)).
  exists 7. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower8_255|].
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
Lemma lower8_63 : Safe 17 17 10 diff8 pool8_63.
Proof. apply (proj2 (choice_law 17 17 9 diff8 pool8_63)).
  exists 6. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower8_127|].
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
Lemma lower8_31 : Safe 17 17 11 diff8 pool8_31.
Proof. apply (proj2 (choice_law 17 17 10 diff8 pool8_31)).
  exists 5. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower8_63|].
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
Lemma lower8_15 : Safe 17 17 12 diff8 pool8_15.
Proof. apply (proj2 (choice_law 17 17 11 diff8 pool8_15)).
  exists 4. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower8_31|].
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
Lemma lower8_7 : Safe 17 17 13 diff8 pool8_7.
Proof. apply (proj2 (choice_law 17 17 12 diff8 pool8_7)).
  exists 3. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower8_15|].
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
Lemma lower8_3 : Safe 17 17 14 diff8 pool8_3.
Proof. apply (proj2 (choice_law 17 17 13 diff8 pool8_3)).
  exists 2. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower8_7|].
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
Lemma lower8_1 : Safe 17 17 15 diff8 pool8_1.
Proof. apply (proj2 (choice_law 17 17 14 diff8 pool8_1)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower8_3|].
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
Lemma lower8_0 : Safe 17 17 16 diff8 Start.
Proof. apply (proj2 (choice_law 17 17 15 diff8 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower8_1|].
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
Theorem claim_8 : Minimum 17 17 17 diff8 view8.
Proof. exact (proj2 (positive_law 17 17 16 diff8 view8) (conj (proj1 (proj2 exhibit_8)) lower8_0)). Qed.
Theorem report_8 : Report 17 19 given8 17 2.
Proof. assert (checked : Indexing 19 forward8 inverse8).
  { intros b h. unfold ltN in h.
    do 19 (destruct b as [|b];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|split;reflexivity]]|]).
    lia. }
  assert (rest : Survivors 17 17 2 diff8).
  { intros j b hj hi hb. unfold ltN,leN,addN in hj,hi,hb.
    do 17 (destruct j as [|j];[lia|]).
    do 2 (destruct j as [|j];[do 17 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. }
  apply (issue_law 17 17 2 forward8 inverse8 given8 17 ltac:(unfold ltN,zero,addN;lia) checked).
  - exists view8. exact claim_8.
  - exact rest. Qed.

Definition forward9 (a : nat) : nat := nth a [1;3;5;7;9;11;13;15;17;19;21;23;25;27;29;31;33;35;37;39;41;43;45;47;49;51;53;55;57;59;61;63;0;2;4;6;8;10;12;14;16;18;20;22;24;26;28;30;32;34;36;38;40;42;44;46;48;50;52;54;56;58;60;62] 0.
Definition inverse9 (a : nat) : nat := nth a [32;0;33;1;34;2;35;3;36;4;37;5;38;6;39;7;40;8;41;9;42;10;43;11;44;12;45;13;46;14;47;15;48;16;49;17;50;18;51;19;52;20;53;21;54;22;55;23;56;24;57;25;58;26;59;27;60;28;61;29;62;30;63;31] 0.
Definition given9 (i b : nat) : bool := nth b (nth i [[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true];[false];[true]] []) false.
Definition diff9 : Menu := Pull forward9 given9.
Definition view9 (a : nat) : nat := nth a [0] 0.
Definition reply9 (a : nat) : nat := nth a [0] 0.
Definition slot9 (a : nat) : nat := nth a [0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0] 0.
Theorem exhibit_9 : both (deny (Whole 1 32 diff9)) (both (Exposes 1 32 1 diff9 view9)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view9 a) 1) (both (ltN (reply9 a) 32)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff9 (reply9 a) (view9 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 1 32 1 diff9 view9).
  { intros x hx. unfold ltN in hx.
    exists (slot9 x).
    do 32 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 1 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 1 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Lemma lower9_0 : Safe 1 32 0 diff9 Start.
Proof. apply (proj2 (base_law 1 32 diff9 Start)).
  exists 0. split;[unfold ltN;lia|reflexivity]. Qed.
Theorem claim_9 : Minimum 1 32 1 diff9 view9.
Proof. exact (proj2 (positive_law 1 32 0 diff9 view9) (conj (proj1 (proj2 exhibit_9)) lower9_0)). Qed.
Theorem report_9 : Report 1 64 given9 1 32.
Proof. assert (checked : Indexing 64 forward9 inverse9).
  { intros b h. unfold ltN in h.
    do 64 (destruct b as [|b];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|split;reflexivity]]|]).
    lia. }
  assert (rest : Survivors 1 32 32 diff9).
  { intros j b hj hi hb. unfold ltN,leN,addN in hj,hi,hb.
    do 32 (destruct j as [|j];[lia|]).
    do 32 (destruct j as [|j];[do 1 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. }
  apply (issue_law 1 32 32 forward9 inverse9 given9 1 ltac:(unfold ltN,zero,addN;lia) checked).
  - exists view9. exact claim_9.
  - exact rest. Qed.
