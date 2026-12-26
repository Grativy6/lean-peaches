From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames LineItems.

Definition diff0 (i b : nat) : bool := nth b (nth i [[true;false;false;false];[false;true;false;false];[false;false;true;false]] []) false.
Definition view0 (a : nat) : nat := nth a [0;1;2] 0.
Definition reply0 (a : nat) : nat := nth a [0;1;2] 0.
Definition slot0 (a : nat) : nat := nth a [0;1;2] 0.
Theorem claim_0 : both (deny (Whole 4 3 diff0)) (both (Exposes 4 3 3 diff0 view0)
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

Definition diff1 (i b : nat) : bool := nth b (nth i [[true;false;false;false];[false;false;false;false];[false;false;true;false]] []) false.
Theorem claim_1 : Whole 4 3 diff1.
Proof. exists 1. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 4 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff2 (i b : nat) : bool := nth b (nth i [[true;true;false];[true;false;true]] []) false.
Definition view2 (a : nat) : nat := nth a [0] 0.
Definition reply2 (a : nat) : nat := nth a [0] 0.
Definition slot2 (a : nat) : nat := nth a [0;0] 0.
Theorem claim_2 : both (deny (Whole 3 2 diff2)) (both (Exposes 3 2 1 diff2 view2)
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

Definition diff3 (i b : nat) : bool := nth b (nth i [[true;true;false];[true;false;true];[false;true;true]] []) false.
Definition view3 (a : nat) : nat := nth a [0;1] 0.
Definition reply3 (a : nat) : nat := nth a [1;2] 0.
Definition slot3 (a : nat) : nat := nth a [0;0;1] 0.
Theorem claim_3 : both (deny (Whole 3 3 diff3)) (both (Exposes 3 3 2 diff3 view3)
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

Definition diff4 (i b : nat) : bool := nth b (nth i [[true;true;false;false];[false;false;true;false];[false;false;false;true]] []) false.
Definition view4 (a : nat) : nat := nth a [0;2;3] 0.
Definition reply4 (a : nat) : nat := nth a [0;1;2] 0.
Definition slot4 (a : nat) : nat := nth a [0;1;2] 0.
Theorem claim_4 : both (deny (Whole 4 3 diff4)) (both (Exposes 4 3 3 diff4 view4)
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

Definition diff5 (i b : nat) : bool := nth b (nth i [] []) false.
Definition view5 (a : nat) : nat := nth a [] 0.
Definition reply5 (a : nat) : nat := nth a [] 0.
Definition slot5 (a : nat) : nat := nth a [] 0.
Theorem claim_5 : both (deny (Whole 0 0 diff5)) (both (Exposes 0 0 0 diff5 view5)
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

Definition diff6 (i b : nat) : bool := nth b (nth i [[]] []) false.
Theorem claim_6 : Whole 0 1 diff6.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  lia. Qed.

Definition diff7 (i b : nat) : bool := nth b (nth i [] []) false.
Definition view7 (a : nat) : nat := nth a [] 0.
Definition reply7 (a : nat) : nat := nth a [] 0.
Definition slot7 (a : nat) : nat := nth a [] 0.
Theorem claim_7 : both (deny (Whole 3 0 diff7)) (both (Exposes 3 0 0 diff7 view7)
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

Definition diff8 (i b : nat) : bool := nth b (nth i [[false;false];[false;false]] []) false.
Theorem claim_8 : Whole 2 2 diff8.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 2 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff9 (i b : nat) : bool := nth b (nth i [[true;true];[true;true]] []) false.
Definition view9 (a : nat) : nat := nth a [0] 0.
Definition reply9 (a : nat) : nat := nth a [0] 0.
Definition slot9 (a : nat) : nat := nth a [0;0] 0.
Theorem claim_9 : both (deny (Whole 2 2 diff9)) (both (Exposes 2 2 1 diff9 view9)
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

Definition diff10 (i b : nat) : bool := nth b (nth i [[true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]] []) false.
Definition view10 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Definition reply10 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Definition slot10 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Theorem claim_10 : both (deny (Whole 17 17 diff10)) (both (Exposes 17 17 17 diff10 view10)
    (allN (fun a => implies (ltN a 17)
      (both (ltN (view10 a) 17) (both (ltN (reply10 a) 17)
        (allN (fun b => implies (ltN b 17)
          (eqB (diff10 (reply10 a) (view10 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 17 17 17 diff10 view10).
  { intros x hx. unfold ltN in hx.
    exists (slot10 x).
    do 17 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 17 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 17 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
