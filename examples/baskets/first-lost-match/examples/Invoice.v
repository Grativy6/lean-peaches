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

Definition raw1 (i b : nat) : bool := nth b (nth i [[true;false];[false;true];[false;false];[false;false]] []) false.
Definition groups1 (a : nat) : nat := nth a [0;0;0;0] 0.
Definition kept1 (a : nat) : nat := nth a [0;1;2] 0.

Definition raw2 (i b : nat) : bool := nth b (nth i [[true;false];[false;true];[false;false];[false;false]] []) false.
Definition groups2 (a : nat) : nat := nth a [0;0;1;0] 0.
Definition kept2 (a : nat) : nat := nth a [0;1] 0.

Definition raw3 (i b : nat) : bool := nth b (nth i [[true;false];[false;true];[false;false]] []) false.
Definition groups3 (a : nat) : nat := nth a [0;0;0] 0.
Definition kept3 (a : nat) : nat := nth a [1;0] 0.

Definition raw4 (i b : nat) : bool := nth b (nth i [] []) false.
Definition groups4 (a : nat) : nat := nth a [] 0.
Definition kept4 (a : nat) : nat := nth a [] 0.

Definition raw5 (i b : nat) : bool := nth b (nth i [[]] []) false.
Definition groups5 (a : nat) : nat := nth a [0] 0.
Definition kept5 (a : nat) : nat := nth a [] 0.

Definition raw6 (i b : nat) : bool := nth b (nth i [[];[]] []) false.
Definition groups6 (a : nat) : nat := nth a [1;0] 0.
Definition kept6 (a : nat) : nat := nth a [0] 0.

Definition raw7 (i b : nat) : bool := nth b (nth i [[true];[false];[true]] []) false.
Definition groups7 (a : nat) : nat := nth a [3;3;3] 0.
Definition kept7 (a : nat) : nat := nth a [1] 0.

Definition raw8 (i b : nat) : bool := nth b (nth i [[true;true;false;false];[false;true;true;false];[false;false;true;true];[true;false;false;true];[false;false;false;false]] []) false.
Definition groups8 (a : nat) : nat := nth a [0;0;0;0;0] 0.
Definition kept8 (a : nat) : nat := nth a [0;1;2;3] 0.

Definition raw9 (i b : nat) : bool := nth b (nth i [[true;true;false];[true;false;true];[false;true;true];[false;false;false]] []) false.
Definition groups9 (a : nat) : nat := nth a [0;0;0;0] 0.
Definition kept9 (a : nat) : nat := nth a [0;1;2] 0.

Definition raw10 (i b : nat) : bool := nth b (nth i [[true;true;false;false];[true;false;true;false];[false;true;true;false];[false;false;false;true];[false;false;false;false]] []) false.
Definition groups10 (a : nat) : nat := nth a [0;0;0;0;0] 0.
Definition kept10 (a : nat) : nat := nth a [0;1;2;3] 0.

Definition raw11 (i b : nat) : bool := nth b (nth i [[true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]] []) false.
Definition groups11 (a : nat) : nat := nth a [0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;1;0] 0.
Definition kept11 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.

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

Definition diff4 : Menu := Delta 2 raw1 groups1 kept1 0.
Theorem claim_4 : Whole 3 3 diff4.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 3 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff5 : Menu := Delta 2 raw1 groups1 kept1 1.
Theorem claim_5 : Whole 3 3 diff5.
Proof. exists 1. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 3 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff6 : Menu := Delta 2 raw1 groups1 kept1 2.
Theorem claim_6 : Whole 3 3 diff6.
Proof. exists 2. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 3 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff7 : Menu := Delta 2 raw1 groups1 kept1 3.
Theorem claim_7 : Whole 3 3 diff7.
Proof. exists 2. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 3 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff8 : Menu := Delta 2 raw2 groups2 kept2 0.
Theorem claim_8 : Whole 3 2 diff8.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 3 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff9 : Menu := Delta 2 raw2 groups2 kept2 1.
Theorem claim_9 : Whole 3 2 diff9.
Proof. exists 1. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 3 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff10 : Menu := Delta 2 raw2 groups2 kept2 2.
Definition view10 (a : nat) : nat := nth a [2] 0.
Definition reply10 (a : nat) : nat := nth a [0] 0.
Definition slot10 (a : nat) : nat := nth a [0;0] 0.
Theorem exhibit_10 : both (deny (Whole 3 2 diff10)) (both (Exposes 3 2 1 diff10 view10)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view10 a) 3) (both (ltN (reply10 a) 2)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff10 (reply10 a) (view10 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 3 2 1 diff10 view10).
  { intros x hx. unfold ltN in hx.
    exists (slot10 x).
    do 2 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 1 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 1 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Lemma lower10_0 : Safe 3 2 0 diff10 Start.
Proof. apply (proj2 (base_law 3 2 diff10 Start)).
  exists 0. split;[unfold ltN;lia|reflexivity]. Qed.
Theorem claim_10 : Minimum 3 2 1 diff10 view10.
Proof. exact (proj2 (positive_law 3 2 0 diff10 view10) (conj (proj1 (proj2 exhibit_10)) lower10_0)). Qed.

Definition diff11 : Menu := Delta 2 raw2 groups2 kept2 3.
Definition view11 (a : nat) : nat := nth a [0;1] 0.
Definition reply11 (a : nat) : nat := nth a [0;1] 0.
Definition slot11 (a : nat) : nat := nth a [0;1] 0.
Theorem exhibit_11 : both (deny (Whole 3 2 diff11)) (both (Exposes 3 2 2 diff11 view11)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view11 a) 3) (both (ltN (reply11 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff11 (reply11 a) (view11 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 3 2 2 diff11 view11).
  { intros x hx. unfold ltN in hx.
    exists (slot11 x).
    do 2 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool11_1 : Pool := After diff11 Start 0.
Lemma lower11_1 : Safe 3 2 0 diff11 pool11_1.
Proof. apply (proj2 (base_law 3 2 diff11 pool11_1)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower11_0 : Safe 3 2 1 diff11 Start.
Proof. apply (proj2 (choice_law 3 2 0 diff11 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower11_1|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_11 : Minimum 3 2 2 diff11 view11.
Proof. exact (proj2 (positive_law 3 2 1 diff11 view11) (conj (proj1 (proj2 exhibit_11)) lower11_0)). Qed.

Definition diff12 : Menu := Delta 2 raw3 groups3 kept3 0.
Theorem claim_12 : Whole 3 2 diff12.
Proof. exists 1. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 3 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff13 : Menu := Delta 2 raw3 groups3 kept3 1.
Theorem claim_13 : Whole 3 2 diff13.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 3 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff14 : Menu := Delta 2 raw3 groups3 kept3 2.
Definition view14 (a : nat) : nat := nth a [0;1] 0.
Definition reply14 (a : nat) : nat := nth a [1;0] 0.
Definition slot14 (a : nat) : nat := nth a [1;0] 0.
Theorem exhibit_14 : both (deny (Whole 3 2 diff14)) (both (Exposes 3 2 2 diff14 view14)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view14 a) 3) (both (ltN (reply14 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff14 (reply14 a) (view14 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 3 2 2 diff14 view14).
  { intros x hx. unfold ltN in hx.
    exists (slot14 x).
    do 2 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool14_2 : Pool := After diff14 Start 1.
Lemma lower14_2 : Safe 3 2 0 diff14 pool14_2.
Proof. apply (proj2 (base_law 3 2 diff14 pool14_2)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower14_0 : Safe 3 2 1 diff14 Start.
Proof. apply (proj2 (choice_law 3 2 0 diff14 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower14_2|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_14 : Minimum 3 2 2 diff14 view14.
Proof. exact (proj2 (positive_law 3 2 1 diff14 view14) (conj (proj1 (proj2 exhibit_14)) lower14_0)). Qed.

Definition diff15 : Menu := Delta 0 raw5 groups5 kept5 0.
Definition view15 (a : nat) : nat := nth a [] 0.
Definition reply15 (a : nat) : nat := nth a [] 0.
Definition slot15 (a : nat) : nat := nth a [] 0.
Theorem exhibit_15 : both (deny (Whole 1 0 diff15)) (both (Exposes 1 0 0 diff15 view15)
    (allN (fun a => implies (ltN a 0)
      (both (ltN (view15 a) 1) (both (ltN (reply15 a) 0)
        (allN (fun b => implies (ltN b 0)
          (eqB (diff15 (reply15 a) (view15 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 1 0 0 diff15 view15).
  { intros x hx. unfold ltN in hx.
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    lia. Qed.
Theorem claim_15 : Minimum 1 0 0 diff15 view15.
Proof. exact (proj2 (Shortest.empty_law 1 0 diff15 view15) eq_refl). Qed.

Definition diff16 : Menu := Delta 0 raw6 groups6 kept6 0.
Theorem claim_16 : Whole 1 1 diff16.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 1 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff17 : Menu := Delta 0 raw6 groups6 kept6 1.
Definition view17 (a : nat) : nat := nth a [0] 0.
Definition reply17 (a : nat) : nat := nth a [0] 0.
Definition slot17 (a : nat) : nat := nth a [0] 0.
Theorem exhibit_17 : both (deny (Whole 1 1 diff17)) (both (Exposes 1 1 1 diff17 view17)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view17 a) 1) (both (ltN (reply17 a) 1)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff17 (reply17 a) (view17 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 1 1 1 diff17 view17).
  { intros x hx. unfold ltN in hx.
    exists (slot17 x).
    do 1 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 1 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 1 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Lemma lower17_0 : Safe 1 1 0 diff17 Start.
Proof. apply (proj2 (base_law 1 1 diff17 Start)).
  exists 0. split;[unfold ltN;lia|reflexivity]. Qed.
Theorem claim_17 : Minimum 1 1 1 diff17 view17.
Proof. exact (proj2 (positive_law 1 1 0 diff17 view17) (conj (proj1 (proj2 exhibit_17)) lower17_0)). Qed.

Definition diff18 : Menu := Delta 1 raw7 groups7 kept7 0.
Theorem claim_18 : Whole 2 1 diff18.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 2 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff19 : Menu := Delta 1 raw7 groups7 kept7 1.
Theorem claim_19 : Whole 2 1 diff19.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 2 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff20 : Menu := Delta 1 raw7 groups7 kept7 2.
Theorem claim_20 : Whole 2 1 diff20.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 2 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff21 : Menu := Delta 4 raw8 groups8 kept8 0.
Theorem claim_21 : Whole 5 4 diff21.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 5 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff22 : Menu := Delta 4 raw8 groups8 kept8 1.
Theorem claim_22 : Whole 5 4 diff22.
Proof. exists 1. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 5 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff23 : Menu := Delta 4 raw8 groups8 kept8 2.
Theorem claim_23 : Whole 5 4 diff23.
Proof. exists 2. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 5 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff24 : Menu := Delta 4 raw8 groups8 kept8 3.
Theorem claim_24 : Whole 5 4 diff24.
Proof. exists 3. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 5 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff25 : Menu := Delta 4 raw8 groups8 kept8 4.
Definition view25 (a : nat) : nat := nth a [0;2] 0.
Definition reply25 (a : nat) : nat := nth a [0;1] 0.
Definition slot25 (a : nat) : nat := nth a [0;1;1;0] 0.
Theorem exhibit_25 : both (deny (Whole 5 4 diff25)) (both (Exposes 5 4 2 diff25 view25)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view25 a) 5) (both (ltN (reply25 a) 4)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff25 (reply25 a) (view25 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 5 4 2 diff25 view25).
  { intros x hx. unfold ltN in hx.
    exists (slot25 x).
    do 4 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool25_1 : Pool := After diff25 Start 0.
Definition pool25_2 : Pool := After diff25 Start 1.
Lemma lower25_2 : Safe 5 4 0 diff25 pool25_2.
Proof. apply (proj2 (base_law 5 4 diff25 pool25_2)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower25_1 : Safe 5 4 0 diff25 pool25_1.
Proof. apply (proj2 (base_law 5 4 diff25 pool25_1)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower25_0 : Safe 5 4 1 diff25 Start.
Proof. apply (proj2 (choice_law 5 4 0 diff25 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower25_1|].
  destruct x as [|x];[exact lower25_2|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_25 : Minimum 5 4 2 diff25 view25.
Proof. exact (proj2 (positive_law 5 4 1 diff25 view25) (conj (proj1 (proj2 exhibit_25)) lower25_0)). Qed.

Definition diff26 : Menu := Delta 3 raw9 groups9 kept9 0.
Theorem claim_26 : Whole 4 3 diff26.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 4 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff27 : Menu := Delta 3 raw9 groups9 kept9 1.
Theorem claim_27 : Whole 4 3 diff27.
Proof. exists 1. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 4 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff28 : Menu := Delta 3 raw9 groups9 kept9 2.
Theorem claim_28 : Whole 4 3 diff28.
Proof. exists 2. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 4 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff29 : Menu := Delta 3 raw9 groups9 kept9 3.
Definition view29 (a : nat) : nat := nth a [0;1] 0.
Definition reply29 (a : nat) : nat := nth a [1;2] 0.
Definition slot29 (a : nat) : nat := nth a [0;0;1] 0.
Theorem exhibit_29 : both (deny (Whole 4 3 diff29)) (both (Exposes 4 3 2 diff29 view29)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view29 a) 4) (both (ltN (reply29 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff29 (reply29 a) (view29 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 4 3 2 diff29 view29).
  { intros x hx. unfold ltN in hx.
    exists (slot29 x).
    do 3 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool29_1 : Pool := After diff29 Start 0.
Definition pool29_2 : Pool := After diff29 Start 1.
Lemma lower29_2 : Safe 4 3 0 diff29 pool29_2.
Proof. apply (proj2 (base_law 4 3 diff29 pool29_2)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower29_1 : Safe 4 3 0 diff29 pool29_1.
Proof. apply (proj2 (base_law 4 3 diff29 pool29_1)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower29_0 : Safe 4 3 1 diff29 Start.
Proof. apply (proj2 (choice_law 4 3 0 diff29 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower29_1|].
  destruct x as [|x];[exact lower29_2|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_29 : Minimum 4 3 2 diff29 view29.
Proof. exact (proj2 (positive_law 4 3 1 diff29 view29) (conj (proj1 (proj2 exhibit_29)) lower29_0)). Qed.

Definition diff30 : Menu := Delta 4 raw10 groups10 kept10 0.
Theorem claim_30 : Whole 5 4 diff30.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 5 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff31 : Menu := Delta 4 raw10 groups10 kept10 1.
Theorem claim_31 : Whole 5 4 diff31.
Proof. exists 1. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 5 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff32 : Menu := Delta 4 raw10 groups10 kept10 2.
Theorem claim_32 : Whole 5 4 diff32.
Proof. exists 2. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 5 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff33 : Menu := Delta 4 raw10 groups10 kept10 3.
Theorem claim_33 : Whole 5 4 diff33.
Proof. exists 3. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 5 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff34 : Menu := Delta 4 raw10 groups10 kept10 4.
Definition view34 (a : nat) : nat := nth a [0;1;3] 0.
Definition reply34 (a : nat) : nat := nth a [1;2;3] 0.
Definition slot34 (a : nat) : nat := nth a [0;0;1;2] 0.
Theorem exhibit_34 : both (deny (Whole 5 4 diff34)) (both (Exposes 5 4 3 diff34 view34)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view34 a) 5) (both (ltN (reply34 a) 4)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff34 (reply34 a) (view34 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 5 4 3 diff34 view34).
  { intros x hx. unfold ltN in hx.
    exists (slot34 x).
    do 4 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 3 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 3 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool34_1 : Pool := After diff34 Start 0.
Definition pool34_2 : Pool := After diff34 Start 1.
Definition pool34_3 : Pool := After diff34 pool34_2 0.
Definition pool34_5 : Pool := After diff34 pool34_1 2.
Definition pool34_6 : Pool := After diff34 pool34_2 2.
Lemma lower34_6 : Safe 5 4 0 diff34 pool34_6.
Proof. apply (proj2 (base_law 5 4 diff34 pool34_6)).
  exists 3. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower34_5 : Safe 5 4 0 diff34 pool34_5.
Proof. apply (proj2 (base_law 5 4 diff34 pool34_5)).
  exists 3. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower34_3 : Safe 5 4 0 diff34 pool34_3.
Proof. apply (proj2 (base_law 5 4 diff34 pool34_3)).
  exists 3. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower34_2 : Safe 5 4 1 diff34 pool34_2.
Proof. apply (proj2 (choice_law 5 4 0 diff34 pool34_2)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower34_3|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower34_6|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower34_1 : Safe 5 4 1 diff34 pool34_1.
Proof. apply (proj2 (choice_law 5 4 0 diff34 pool34_1)).
  exists 2. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x].
  { refine (change_pool _ lower34_3). intros b hb.
    do 4 (destruct b as [|b];[reflexivity|]).
    lia. }
  destruct x as [|x];[exact lower34_5|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower34_0 : Safe 5 4 2 diff34 Start.
Proof. apply (proj2 (choice_law 5 4 1 diff34 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower34_1|].
  destruct x as [|x];[exact lower34_2|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_34 : Minimum 5 4 3 diff34 view34.
Proof. exact (proj2 (positive_law 5 4 2 diff34 view34) (conj (proj1 (proj2 exhibit_34)) lower34_0)). Qed.

Definition diff35 : Menu := Delta 16 raw11 groups11 kept11 0.
Theorem claim_35 : Whole 17 17 diff35.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff36 : Menu := Delta 16 raw11 groups11 kept11 1.
Theorem claim_36 : Whole 17 17 diff36.
Proof. exists 1. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff37 : Menu := Delta 16 raw11 groups11 kept11 2.
Theorem claim_37 : Whole 17 17 diff37.
Proof. exists 2. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff38 : Menu := Delta 16 raw11 groups11 kept11 3.
Theorem claim_38 : Whole 17 17 diff38.
Proof. exists 3. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff39 : Menu := Delta 16 raw11 groups11 kept11 4.
Theorem claim_39 : Whole 17 17 diff39.
Proof. exists 4. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff40 : Menu := Delta 16 raw11 groups11 kept11 5.
Theorem claim_40 : Whole 17 17 diff40.
Proof. exists 5. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff41 : Menu := Delta 16 raw11 groups11 kept11 6.
Theorem claim_41 : Whole 17 17 diff41.
Proof. exists 6. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff42 : Menu := Delta 16 raw11 groups11 kept11 7.
Theorem claim_42 : Whole 17 17 diff42.
Proof. exists 7. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff43 : Menu := Delta 16 raw11 groups11 kept11 8.
Theorem claim_43 : Whole 17 17 diff43.
Proof. exists 8. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff44 : Menu := Delta 16 raw11 groups11 kept11 9.
Theorem claim_44 : Whole 17 17 diff44.
Proof. exists 9. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff45 : Menu := Delta 16 raw11 groups11 kept11 10.
Theorem claim_45 : Whole 17 17 diff45.
Proof. exists 10. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff46 : Menu := Delta 16 raw11 groups11 kept11 11.
Theorem claim_46 : Whole 17 17 diff46.
Proof. exists 11. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff47 : Menu := Delta 16 raw11 groups11 kept11 12.
Theorem claim_47 : Whole 17 17 diff47.
Proof. exists 12. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff48 : Menu := Delta 16 raw11 groups11 kept11 13.
Theorem claim_48 : Whole 17 17 diff48.
Proof. exists 13. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff49 : Menu := Delta 16 raw11 groups11 kept11 14.
Theorem claim_49 : Whole 17 17 diff49.
Proof. exists 14. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff50 : Menu := Delta 16 raw11 groups11 kept11 15.
Theorem claim_50 : Whole 17 17 diff50.
Proof. exists 15. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff51 : Menu := Delta 16 raw11 groups11 kept11 16.
Theorem claim_51 : Whole 17 17 diff51.
Proof. exists 16. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff52 : Menu := Delta 16 raw11 groups11 kept11 17.
Definition view52 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Definition reply52 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Definition slot52 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Theorem exhibit_52 : both (deny (Whole 17 17 diff52)) (both (Exposes 17 17 17 diff52 view52)
    (allN (fun a => implies (ltN a 17)
      (both (ltN (view52 a) 17) (both (ltN (reply52 a) 17)
        (allN (fun b => implies (ltN b 17)
          (eqB (diff52 (reply52 a) (view52 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 17 17 17 diff52 view52).
  { intros x hx. unfold ltN in hx.
    exists (slot52 x).
    do 17 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 17 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 17 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool52_1 : Pool := After diff52 Start 0.
Definition pool52_3 : Pool := After diff52 pool52_1 1.
Definition pool52_7 : Pool := After diff52 pool52_3 2.
Definition pool52_15 : Pool := After diff52 pool52_7 3.
Definition pool52_31 : Pool := After diff52 pool52_15 4.
Definition pool52_63 : Pool := After diff52 pool52_31 5.
Definition pool52_127 : Pool := After diff52 pool52_63 6.
Definition pool52_255 : Pool := After diff52 pool52_127 7.
Definition pool52_511 : Pool := After diff52 pool52_255 8.
Definition pool52_1023 : Pool := After diff52 pool52_511 9.
Definition pool52_2047 : Pool := After diff52 pool52_1023 10.
Definition pool52_4095 : Pool := After diff52 pool52_2047 11.
Definition pool52_8191 : Pool := After diff52 pool52_4095 12.
Definition pool52_16383 : Pool := After diff52 pool52_8191 13.
Definition pool52_32767 : Pool := After diff52 pool52_16383 14.
Definition pool52_65535 : Pool := After diff52 pool52_32767 15.
Lemma lower52_65535 : Safe 17 17 0 diff52 pool52_65535.
Proof. apply (proj2 (base_law 17 17 diff52 pool52_65535)).
  exists 16. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower52_32767 : Safe 17 17 1 diff52 pool52_32767.
Proof. apply (proj2 (choice_law 17 17 0 diff52 pool52_32767)).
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
  destruct x as [|x];[exact lower52_65535|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower52_16383 : Safe 17 17 2 diff52 pool52_16383.
Proof. apply (proj2 (choice_law 17 17 1 diff52 pool52_16383)).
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
  destruct x as [|x];[exact lower52_32767|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower52_8191 : Safe 17 17 3 diff52 pool52_8191.
Proof. apply (proj2 (choice_law 17 17 2 diff52 pool52_8191)).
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
  destruct x as [|x];[exact lower52_16383|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower52_4095 : Safe 17 17 4 diff52 pool52_4095.
Proof. apply (proj2 (choice_law 17 17 3 diff52 pool52_4095)).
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
  destruct x as [|x];[exact lower52_8191|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower52_2047 : Safe 17 17 5 diff52 pool52_2047.
Proof. apply (proj2 (choice_law 17 17 4 diff52 pool52_2047)).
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
  destruct x as [|x];[exact lower52_4095|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower52_1023 : Safe 17 17 6 diff52 pool52_1023.
Proof. apply (proj2 (choice_law 17 17 5 diff52 pool52_1023)).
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
  destruct x as [|x];[exact lower52_2047|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower52_511 : Safe 17 17 7 diff52 pool52_511.
Proof. apply (proj2 (choice_law 17 17 6 diff52 pool52_511)).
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
  destruct x as [|x];[exact lower52_1023|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower52_255 : Safe 17 17 8 diff52 pool52_255.
Proof. apply (proj2 (choice_law 17 17 7 diff52 pool52_255)).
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
  destruct x as [|x];[exact lower52_511|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower52_127 : Safe 17 17 9 diff52 pool52_127.
Proof. apply (proj2 (choice_law 17 17 8 diff52 pool52_127)).
  exists 7. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower52_255|].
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
Lemma lower52_63 : Safe 17 17 10 diff52 pool52_63.
Proof. apply (proj2 (choice_law 17 17 9 diff52 pool52_63)).
  exists 6. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower52_127|].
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
Lemma lower52_31 : Safe 17 17 11 diff52 pool52_31.
Proof. apply (proj2 (choice_law 17 17 10 diff52 pool52_31)).
  exists 5. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower52_63|].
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
Lemma lower52_15 : Safe 17 17 12 diff52 pool52_15.
Proof. apply (proj2 (choice_law 17 17 11 diff52 pool52_15)).
  exists 4. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower52_31|].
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
Lemma lower52_7 : Safe 17 17 13 diff52 pool52_7.
Proof. apply (proj2 (choice_law 17 17 12 diff52 pool52_7)).
  exists 3. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower52_15|].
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
Lemma lower52_3 : Safe 17 17 14 diff52 pool52_3.
Proof. apply (proj2 (choice_law 17 17 13 diff52 pool52_3)).
  exists 2. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower52_7|].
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
Lemma lower52_1 : Safe 17 17 15 diff52 pool52_1.
Proof. apply (proj2 (choice_law 17 17 14 diff52 pool52_1)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower52_3|].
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
Lemma lower52_0 : Safe 17 17 16 diff52 Start.
Proof. apply (proj2 (choice_law 17 17 15 diff52 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower52_1|].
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
Theorem claim_52 : Minimum 17 17 17 diff52 view52.
Proof. exact (proj2 (positive_law 17 17 16 diff52 view52) (conj (proj1 (proj2 exhibit_52)) lower52_0)). Qed.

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

Theorem report_1 (h : nat) (hh : 0<h) : Sound 2 h 4 raw1 groups1 3 kept1.
Proof. assert (fit : Fits 3 4 kept1).
  { intros b hb. unfold ltN in hb.
    do 3 (destruct b as [|b];[apply Nat.ltb_lt;reflexivity|]).
    lia. }
  apply (proj2 (KeepQuotes.exact_law 2 h 4 raw1 groups1 3 kept1 hh)).
  split;[exact fit|].
  intros b hb. unfold ltN in hb.
  destruct b as [|b];[exact (proj1 (FirstReview.target_law 2 raw1 groups1 3 kept1 0) claim_4)|].
  destruct b as [|b];[exact (proj1 (FirstReview.target_law 2 raw1 groups1 3 kept1 1) claim_5)|].
  destruct b as [|b];[exact (proj1 (FirstReview.target_law 2 raw1 groups1 3 kept1 2) claim_6)|].
  destruct b as [|b];[exact (proj1 (FirstReview.target_law 2 raw1 groups1 3 kept1 3) claim_7)|].
  lia. Qed.

Theorem report_2 (h : nat) (hh : 0<h) : Earliest 2 h 4 raw2 groups2 2 kept2 1.
Proof. assert (fit : Fits 2 4 kept2).
  { intros b hb. unfold ltN in hb.
    do 2 (destruct b as [|b];[apply Nat.ltb_lt;reflexivity|]).
    lia. }
  apply (proj2 (FirstReview.price_law 2 h 4 raw2 groups2 2 kept2 1 hh fit)).
  split;[exists 2;split;[unfold ltN;lia|exists view10;exact claim_10]|].
  intros b hb. unfold ltN in hb.
  destruct b as [|b];[left;exact claim_8|].
  destruct b as [|b];[left;exact claim_9|].
  destruct b as [|b];[right;exists 1;split;[exists view10;exact claim_10|unfold leN;lia]|].
  destruct b as [|b];[right;exists 2;split;[exists view11;exact claim_11|unfold leN;lia]|].
  lia. Qed.
Theorem witness_2 (h : nat) (hh : 0<h) : both (InScope 2 h 4 raw2 groups2 (Screen 2 raw2 groups2 2))
    (both (FitsView (addN 2 h) 1 (Screen 2 raw2 groups2 2) (Lift 2 raw2 2 view10) 2)
      (deny (Has (addN 2 h) 2 1 (Pull kept2 (Screen 2 raw2 groups2 2)) (Lift 2 raw2 2 view10)))).
Proof. destruct (FirstReview.realize_law 2 h raw2 groups2 2 kept2 1 2 view10 hh) as [a b]. split;[apply screen_law|].
  exact (conj a (proj2 (view_law _ _ _ _ _) (b (proj1 claim_10)))). Qed.

Theorem report_3 (h : nat) (hh : 0<h) : Earliest 2 h 3 raw3 groups3 2 kept3 2.
Proof. assert (fit : Fits 2 3 kept3).
  { intros b hb. unfold ltN in hb.
    do 2 (destruct b as [|b];[apply Nat.ltb_lt;reflexivity|]).
    lia. }
  apply (proj2 (FirstReview.price_law 2 h 3 raw3 groups3 2 kept3 2 hh fit)).
  split;[exists 2;split;[unfold ltN;lia|exists view14;exact claim_14]|].
  intros b hb. unfold ltN in hb.
  destruct b as [|b];[left;exact claim_12|].
  destruct b as [|b];[left;exact claim_13|].
  destruct b as [|b];[right;exists 2;split;[exists view14;exact claim_14|unfold leN;lia]|].
  lia. Qed.
Theorem witness_3 (h : nat) (hh : 0<h) : both (InScope 2 h 3 raw3 groups3 (Screen 2 raw3 groups3 2))
    (both (FitsView (addN 2 h) 2 (Screen 2 raw3 groups3 2) (Lift 2 raw3 2 view14) 2)
      (deny (Has (addN 2 h) 2 2 (Pull kept3 (Screen 2 raw3 groups3 2)) (Lift 2 raw3 2 view14)))).
Proof. destruct (FirstReview.realize_law 2 h raw3 groups3 2 kept3 2 2 view14 hh) as [a b]. split;[apply screen_law|].
  exact (conj a (proj2 (view_law _ _ _ _ _) (b (proj1 claim_14)))). Qed.

Theorem report_4 (h : nat) (hh : 0<h) : Sound 0 h 0 raw4 groups4 0 kept4.
Proof. assert (fit : Fits 0 0 kept4).
  { intros b hb. unfold ltN in hb.
    lia. }
  apply (proj2 (KeepQuotes.exact_law 0 h 0 raw4 groups4 0 kept4 hh)).
  split;[exact fit|].
  intros b hb. unfold ltN in hb.
  lia. Qed.

Theorem report_5 (h : nat) (hh : 0<h) : Earliest 0 h 1 raw5 groups5 0 kept5 0.
Proof. assert (fit : Fits 0 1 kept5).
  { intros b hb. unfold ltN in hb.
    lia. }
  apply (proj2 (FirstReview.price_law 0 h 1 raw5 groups5 0 kept5 0 hh fit)).
  split;[exists 0;split;[unfold ltN;lia|exists view15;exact claim_15]|].
  intros b hb. unfold ltN in hb.
  destruct b as [|b];[right;exists 0;split;[exists view15;exact claim_15|unfold leN;lia]|].
  lia. Qed.
Theorem witness_5 (h : nat) (hh : 0<h) : both (InScope 0 h 1 raw5 groups5 (Screen 0 raw5 groups5 0))
    (both (FitsView (addN 0 h) 0 (Screen 0 raw5 groups5 0) (Lift 0 raw5 0 view15) 0)
      (deny (Has (addN 0 h) 0 0 (Pull kept5 (Screen 0 raw5 groups5 0)) (Lift 0 raw5 0 view15)))).
Proof. destruct (FirstReview.realize_law 0 h raw5 groups5 0 kept5 0 0 view15 hh) as [a b]. split;[apply screen_law|].
  exact (conj a (proj2 (view_law _ _ _ _ _) (b (proj1 claim_15)))). Qed.

Theorem report_6 (h : nat) (hh : 0<h) : Earliest 0 h 2 raw6 groups6 1 kept6 1.
Proof. assert (fit : Fits 1 2 kept6).
  { intros b hb. unfold ltN in hb.
    do 1 (destruct b as [|b];[apply Nat.ltb_lt;reflexivity|]).
    lia. }
  apply (proj2 (FirstReview.price_law 0 h 2 raw6 groups6 1 kept6 1 hh fit)).
  split;[exists 1;split;[unfold ltN;lia|exists view17;exact claim_17]|].
  intros b hb. unfold ltN in hb.
  destruct b as [|b];[left;exact claim_16|].
  destruct b as [|b];[right;exists 1;split;[exists view17;exact claim_17|unfold leN;lia]|].
  lia. Qed.
Theorem witness_6 (h : nat) (hh : 0<h) : both (InScope 0 h 2 raw6 groups6 (Screen 0 raw6 groups6 1))
    (both (FitsView (addN 0 h) 1 (Screen 0 raw6 groups6 1) (Lift 0 raw6 1 view17) 1)
      (deny (Has (addN 0 h) 1 1 (Pull kept6 (Screen 0 raw6 groups6 1)) (Lift 0 raw6 1 view17)))).
Proof. destruct (FirstReview.realize_law 0 h raw6 groups6 1 kept6 1 1 view17 hh) as [a b]. split;[apply screen_law|].
  exact (conj a (proj2 (view_law _ _ _ _ _) (b (proj1 claim_17)))). Qed.

Theorem report_7 (h : nat) (hh : 0<h) : Sound 1 h 3 raw7 groups7 1 kept7.
Proof. assert (fit : Fits 1 3 kept7).
  { intros b hb. unfold ltN in hb.
    do 1 (destruct b as [|b];[apply Nat.ltb_lt;reflexivity|]).
    lia. }
  apply (proj2 (KeepQuotes.exact_law 1 h 3 raw7 groups7 1 kept7 hh)).
  split;[exact fit|].
  intros b hb. unfold ltN in hb.
  destruct b as [|b];[exact (proj1 (FirstReview.target_law 1 raw7 groups7 1 kept7 0) claim_18)|].
  destruct b as [|b];[exact (proj1 (FirstReview.target_law 1 raw7 groups7 1 kept7 1) claim_19)|].
  destruct b as [|b];[exact (proj1 (FirstReview.target_law 1 raw7 groups7 1 kept7 2) claim_20)|].
  lia. Qed.

Theorem report_8 (h : nat) (hh : 0<h) : Earliest 4 h 5 raw8 groups8 4 kept8 2.
Proof. assert (fit : Fits 4 5 kept8).
  { intros b hb. unfold ltN in hb.
    do 4 (destruct b as [|b];[apply Nat.ltb_lt;reflexivity|]).
    lia. }
  apply (proj2 (FirstReview.price_law 4 h 5 raw8 groups8 4 kept8 2 hh fit)).
  split;[exists 4;split;[unfold ltN;lia|exists view25;exact claim_25]|].
  intros b hb. unfold ltN in hb.
  destruct b as [|b];[left;exact claim_21|].
  destruct b as [|b];[left;exact claim_22|].
  destruct b as [|b];[left;exact claim_23|].
  destruct b as [|b];[left;exact claim_24|].
  destruct b as [|b];[right;exists 2;split;[exists view25;exact claim_25|unfold leN;lia]|].
  lia. Qed.
Theorem witness_8 (h : nat) (hh : 0<h) : both (InScope 4 h 5 raw8 groups8 (Screen 4 raw8 groups8 4))
    (both (FitsView (addN 4 h) 2 (Screen 4 raw8 groups8 4) (Lift 4 raw8 4 view25) 4)
      (deny (Has (addN 4 h) 4 2 (Pull kept8 (Screen 4 raw8 groups8 4)) (Lift 4 raw8 4 view25)))).
Proof. destruct (FirstReview.realize_law 4 h raw8 groups8 4 kept8 2 4 view25 hh) as [a b]. split;[apply screen_law|].
  exact (conj a (proj2 (view_law _ _ _ _ _) (b (proj1 claim_25)))). Qed.

Theorem report_9 (h : nat) (hh : 0<h) : Earliest 3 h 4 raw9 groups9 3 kept9 2.
Proof. assert (fit : Fits 3 4 kept9).
  { intros b hb. unfold ltN in hb.
    do 3 (destruct b as [|b];[apply Nat.ltb_lt;reflexivity|]).
    lia. }
  apply (proj2 (FirstReview.price_law 3 h 4 raw9 groups9 3 kept9 2 hh fit)).
  split;[exists 3;split;[unfold ltN;lia|exists view29;exact claim_29]|].
  intros b hb. unfold ltN in hb.
  destruct b as [|b];[left;exact claim_26|].
  destruct b as [|b];[left;exact claim_27|].
  destruct b as [|b];[left;exact claim_28|].
  destruct b as [|b];[right;exists 2;split;[exists view29;exact claim_29|unfold leN;lia]|].
  lia. Qed.
Theorem witness_9 (h : nat) (hh : 0<h) : both (InScope 3 h 4 raw9 groups9 (Screen 3 raw9 groups9 3))
    (both (FitsView (addN 3 h) 2 (Screen 3 raw9 groups9 3) (Lift 3 raw9 3 view29) 3)
      (deny (Has (addN 3 h) 3 2 (Pull kept9 (Screen 3 raw9 groups9 3)) (Lift 3 raw9 3 view29)))).
Proof. destruct (FirstReview.realize_law 3 h raw9 groups9 3 kept9 2 3 view29 hh) as [a b]. split;[apply screen_law|].
  exact (conj a (proj2 (view_law _ _ _ _ _) (b (proj1 claim_29)))). Qed.

Theorem report_10 (h : nat) (hh : 0<h) : Earliest 4 h 5 raw10 groups10 4 kept10 3.
Proof. assert (fit : Fits 4 5 kept10).
  { intros b hb. unfold ltN in hb.
    do 4 (destruct b as [|b];[apply Nat.ltb_lt;reflexivity|]).
    lia. }
  apply (proj2 (FirstReview.price_law 4 h 5 raw10 groups10 4 kept10 3 hh fit)).
  split;[exists 4;split;[unfold ltN;lia|exists view34;exact claim_34]|].
  intros b hb. unfold ltN in hb.
  destruct b as [|b];[left;exact claim_30|].
  destruct b as [|b];[left;exact claim_31|].
  destruct b as [|b];[left;exact claim_32|].
  destruct b as [|b];[left;exact claim_33|].
  destruct b as [|b];[right;exists 3;split;[exists view34;exact claim_34|unfold leN;lia]|].
  lia. Qed.
Theorem witness_10 (h : nat) (hh : 0<h) : both (InScope 4 h 5 raw10 groups10 (Screen 4 raw10 groups10 4))
    (both (FitsView (addN 4 h) 3 (Screen 4 raw10 groups10 4) (Lift 4 raw10 4 view34) 4)
      (deny (Has (addN 4 h) 4 3 (Pull kept10 (Screen 4 raw10 groups10 4)) (Lift 4 raw10 4 view34)))).
Proof. destruct (FirstReview.realize_law 4 h raw10 groups10 4 kept10 3 4 view34 hh) as [a b]. split;[apply screen_law|].
  exact (conj a (proj2 (view_law _ _ _ _ _) (b (proj1 claim_34)))). Qed.

Theorem report_11 (h : nat) (hh : 0<h) : Earliest 16 h 18 raw11 groups11 17 kept11 17.
Proof. assert (fit : Fits 17 18 kept11).
  { intros b hb. unfold ltN in hb.
    do 17 (destruct b as [|b];[apply Nat.ltb_lt;reflexivity|]).
    lia. }
  apply (proj2 (FirstReview.price_law 16 h 18 raw11 groups11 17 kept11 17 hh fit)).
  split;[exists 17;split;[unfold ltN;lia|exists view52;exact claim_52]|].
  intros b hb. unfold ltN in hb.
  destruct b as [|b];[left;exact claim_35|].
  destruct b as [|b];[left;exact claim_36|].
  destruct b as [|b];[left;exact claim_37|].
  destruct b as [|b];[left;exact claim_38|].
  destruct b as [|b];[left;exact claim_39|].
  destruct b as [|b];[left;exact claim_40|].
  destruct b as [|b];[left;exact claim_41|].
  destruct b as [|b];[left;exact claim_42|].
  destruct b as [|b];[left;exact claim_43|].
  destruct b as [|b];[left;exact claim_44|].
  destruct b as [|b];[left;exact claim_45|].
  destruct b as [|b];[left;exact claim_46|].
  destruct b as [|b];[left;exact claim_47|].
  destruct b as [|b];[left;exact claim_48|].
  destruct b as [|b];[left;exact claim_49|].
  destruct b as [|b];[left;exact claim_50|].
  destruct b as [|b];[left;exact claim_51|].
  destruct b as [|b];[right;exists 17;split;[exists view52;exact claim_52|unfold leN;lia]|].
  lia. Qed.
Theorem witness_11 (h : nat) (hh : 0<h) : both (InScope 16 h 18 raw11 groups11 (Screen 16 raw11 groups11 17))
    (both (FitsView (addN 16 h) 17 (Screen 16 raw11 groups11 17) (Lift 16 raw11 17 view52) 17)
      (deny (Has (addN 16 h) 17 17 (Pull kept11 (Screen 16 raw11 groups11 17)) (Lift 16 raw11 17 view52)))).
Proof. destruct (FirstReview.realize_law 16 h raw11 groups11 17 kept11 17 17 view52 hh) as [a b]. split;[apply screen_law|].
  exact (conj a (proj2 (view_law _ _ _ _ _) (b (proj1 claim_52)))). Qed.
