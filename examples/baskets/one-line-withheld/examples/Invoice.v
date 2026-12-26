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

Definition given1 (i b : nat) : bool := nth b (nth i [[false;true;false;false];[false;false;true;false];[false;false;false;true]] []) false.
Definition diff2 : Menu := Public zero given1.
Definition view2 (a : nat) : nat := nth a [1;2;3] 0.
Definition reply2 (a : nat) : nat := nth a [0;1;2] 0.
Definition slot2 (a : nat) : nat := nth a [0;1;2] 0.
Theorem exhibit_2 : both (deny (Whole 4 3 diff2)) (both (Exposes 4 3 3 diff2 view2)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view2 a) 4) (both (ltN (reply2 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff2 (reply2 a) (view2 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 4 3 3 diff2 view2).
  { intros x hx. unfold ltN in hx.
    exists (slot2 x).
    do 3 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 3 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 3 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool2_2 : Pool := After diff2 Start 1.
Definition pool2_6 : Pool := After diff2 pool2_2 2.
Lemma lower2_6 : Safe 4 3 0 diff2 pool2_6.
Proof. apply (proj2 (base_law 4 3 diff2 pool2_6)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower2_2 : Safe 4 3 1 diff2 pool2_2.
Proof. apply (proj2 (choice_law 4 3 0 diff2 pool2_2)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower2_6|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower2_0 : Safe 4 3 2 diff2 Start.
Proof. apply (proj2 (choice_law 4 3 1 diff2 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower2_2|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_2 : Minimum 4 3 3 diff2 view2.
Proof. exact (proj2 (positive_law 4 3 2 diff2 view2) (conj (proj1 (proj2 exhibit_2)) lower2_0)). Qed.

Definition diff3 : Menu := Peak 4 zero given1.
Definition view3 (a : nat) : nat := nth a [1;2;3] 0.
Definition reply3 (a : nat) : nat := nth a [0;1;2] 0.
Definition slot3 (a : nat) : nat := nth a [0;1;2] 0.
Theorem exhibit_3 : both (deny (Whole 4 3 diff3)) (both (Exposes 4 3 3 diff3 view3)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view3 a) 4) (both (ltN (reply3 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff3 (reply3 a) (view3 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 4 3 3 diff3 view3).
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
Definition pool3_2 : Pool := After diff3 Start 1.
Definition pool3_6 : Pool := After diff3 pool3_2 2.
Lemma lower3_6 : Safe 4 3 0 diff3 pool3_6.
Proof. apply (proj2 (base_law 4 3 diff3 pool3_6)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower3_2 : Safe 4 3 1 diff3 pool3_2.
Proof. apply (proj2 (choice_law 4 3 0 diff3 pool3_2)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower3_6|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower3_0 : Safe 4 3 2 diff3 Start.
Proof. apply (proj2 (choice_law 4 3 1 diff3 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower3_2|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_3 : Minimum 4 3 3 diff3 view3.
Proof. exact (proj2 (positive_law 4 3 2 diff3 view3) (conj (proj1 (proj2 exhibit_3)) lower3_0)). Qed.
Theorem report_1 : both (deny (MayMatch 4 3 zero given1)) (allN (fun r => iffP (Possible 4 3 zero given1 r) (both (ltN zero r) (leN r 3)))).
Proof. split.
  - intro h. apply (proj1 (match_law _ _ _ _) ) in h.
    assert (e : someN (Cost 4 3 (Public zero given1))) by (exists 3,view2;exact claim_2).
    exact (proj2 (find_law _ _ _) e h).
  - destruct (interval_law 4 3 zero given1 ltac:(unfold ltN,zero;lia) ltac:(unfold ltN,zero;lia)) as [u [[w opt] span]].
    pose proof (unique_law _ _ _ _ _ _ _ opt claim_3) as e. unfold eqN in e. subst u. exact span. Qed.

Definition given2 (i b : nat) : bool := nth b (nth i [[false;true;true;false];[false;true;false;true];[false;false;true;true]] []) false.
Definition diff4 : Menu := Public zero given2.
Definition view4 (a : nat) : nat := nth a [1;2] 0.
Definition reply4 (a : nat) : nat := nth a [1;2] 0.
Definition slot4 (a : nat) : nat := nth a [0;0;1] 0.
Theorem exhibit_4 : both (deny (Whole 4 3 diff4)) (both (Exposes 4 3 2 diff4 view4)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view4 a) 4) (both (ltN (reply4 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff4 (reply4 a) (view4 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 4 3 2 diff4 view4).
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
Definition pool4_2 : Pool := After diff4 Start 1.
Definition pool4_4 : Pool := After diff4 Start 2.
Lemma lower4_4 : Safe 4 3 0 diff4 pool4_4.
Proof. apply (proj2 (base_law 4 3 diff4 pool4_4)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower4_2 : Safe 4 3 0 diff4 pool4_2.
Proof. apply (proj2 (base_law 4 3 diff4 pool4_2)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower4_0 : Safe 4 3 1 diff4 Start.
Proof. apply (proj2 (choice_law 4 3 0 diff4 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower4_2|].
  destruct x as [|x];[exact lower4_4|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_4 : Minimum 4 3 2 diff4 view4.
Proof. exact (proj2 (positive_law 4 3 1 diff4 view4) (conj (proj1 (proj2 exhibit_4)) lower4_0)). Qed.

Definition diff5 : Menu := Peak 4 zero given2.
Definition view5 (a : nat) : nat := nth a [1;2] 0.
Definition reply5 (a : nat) : nat := nth a [1;2] 0.
Definition slot5 (a : nat) : nat := nth a [0;0;1] 0.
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
Definition pool5_2 : Pool := After diff5 Start 1.
Definition pool5_4 : Pool := After diff5 Start 2.
Lemma lower5_4 : Safe 4 3 0 diff5 pool5_4.
Proof. apply (proj2 (base_law 4 3 diff5 pool5_4)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower5_2 : Safe 4 3 0 diff5 pool5_2.
Proof. apply (proj2 (base_law 4 3 diff5 pool5_2)).
  exists 2. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower5_0 : Safe 4 3 1 diff5 Start.
Proof. apply (proj2 (choice_law 4 3 0 diff5 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower5_2|].
  destruct x as [|x];[exact lower5_4|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_5 : Minimum 4 3 2 diff5 view5.
Proof. exact (proj2 (positive_law 4 3 1 diff5 view5) (conj (proj1 (proj2 exhibit_5)) lower5_0)). Qed.
Theorem report_2 : both (deny (MayMatch 4 3 zero given2)) (allN (fun r => iffP (Possible 4 3 zero given2 r) (both (ltN zero r) (leN r 2)))).
Proof. split.
  - intro h. apply (proj1 (match_law _ _ _ _) ) in h.
    assert (e : someN (Cost 4 3 (Public zero given2))) by (exists 2,view4;exact claim_4).
    exact (proj2 (find_law _ _ _) e h).
  - destruct (interval_law 4 3 zero given2 ltac:(unfold ltN,zero;lia) ltac:(unfold ltN,zero;lia)) as [u [[w opt] span]].
    pose proof (unique_law _ _ _ _ _ _ _ opt claim_5) as e. unfold eqN in e. subst u. exact span. Qed.

Definition given3 (i b : nat) : bool := nth b (nth i [[false;true;true;false];[false;true;false;true]] []) false.
Definition diff6 : Menu := Public zero given3.
Definition view6 (a : nat) : nat := nth a [1] 0.
Definition reply6 (a : nat) : nat := nth a [0] 0.
Definition slot6 (a : nat) : nat := nth a [0;0] 0.
Theorem exhibit_6 : both (deny (Whole 4 2 diff6)) (both (Exposes 4 2 1 diff6 view6)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view6 a) 4) (both (ltN (reply6 a) 2)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff6 (reply6 a) (view6 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 4 2 1 diff6 view6).
  { intros x hx. unfold ltN in hx.
    exists (slot6 x).
    do 2 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 1 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 1 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Lemma lower6_0 : Safe 4 2 0 diff6 Start.
Proof. apply (proj2 (base_law 4 2 diff6 Start)).
  exists 0. split;[unfold ltN;lia|reflexivity]. Qed.
Theorem claim_6 : Minimum 4 2 1 diff6 view6.
Proof. exact (proj2 (positive_law 4 2 0 diff6 view6) (conj (proj1 (proj2 exhibit_6)) lower6_0)). Qed.

Definition diff7 : Menu := Peak 4 zero given3.
Definition view7 (a : nat) : nat := nth a [1] 0.
Definition reply7 (a : nat) : nat := nth a [0] 0.
Definition slot7 (a : nat) : nat := nth a [0;0] 0.
Theorem exhibit_7 : both (deny (Whole 4 2 diff7)) (both (Exposes 4 2 1 diff7 view7)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view7 a) 4) (both (ltN (reply7 a) 2)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff7 (reply7 a) (view7 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 4 2 1 diff7 view7).
  { intros x hx. unfold ltN in hx.
    exists (slot7 x).
    do 2 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 1 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 1 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Lemma lower7_0 : Safe 4 2 0 diff7 Start.
Proof. apply (proj2 (base_law 4 2 diff7 Start)).
  exists 0. split;[unfold ltN;lia|reflexivity]. Qed.
Theorem claim_7 : Minimum 4 2 1 diff7 view7.
Proof. exact (proj2 (positive_law 4 2 0 diff7 view7) (conj (proj1 (proj2 exhibit_7)) lower7_0)). Qed.
Theorem report_3 : both (deny (MayMatch 4 2 zero given3)) (allN (fun r => iffP (Possible 4 2 zero given3 r) (both (ltN zero r) (leN r 1)))).
Proof. split.
  - intro h. apply (proj1 (match_law _ _ _ _) ) in h.
    assert (e : someN (Cost 4 2 (Public zero given3))) by (exists 1,view6;exact claim_6).
    exact (proj2 (find_law _ _ _) e h).
  - destruct (interval_law 4 2 zero given3 ltac:(unfold ltN,zero;lia) ltac:(unfold ltN,zero;lia)) as [u [[w opt] span]].
    pose proof (unique_law _ _ _ _ _ _ _ opt claim_7) as e. unfold eqN in e. subst u. exact span. Qed.

Definition given4 (i b : nat) : bool := nth b (nth i [[false;true]] []) false.
Definition diff8 : Menu := Public zero given4.
Definition view8 (a : nat) : nat := nth a [1] 0.
Definition reply8 (a : nat) : nat := nth a [0] 0.
Definition slot8 (a : nat) : nat := nth a [0] 0.
Theorem exhibit_8 : both (deny (Whole 2 1 diff8)) (both (Exposes 2 1 1 diff8 view8)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view8 a) 2) (both (ltN (reply8 a) 1)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff8 (reply8 a) (view8 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 2 1 1 diff8 view8).
  { intros x hx. unfold ltN in hx.
    exists (slot8 x).
    do 1 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 1 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 1 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Lemma lower8_0 : Safe 2 1 0 diff8 Start.
Proof. apply (proj2 (base_law 2 1 diff8 Start)).
  exists 0. split;[unfold ltN;lia|reflexivity]. Qed.
Theorem claim_8 : Minimum 2 1 1 diff8 view8.
Proof. exact (proj2 (positive_law 2 1 0 diff8 view8) (conj (proj1 (proj2 exhibit_8)) lower8_0)). Qed.

Definition diff9 : Menu := Peak 2 zero given4.
Definition view9 (a : nat) : nat := nth a [1] 0.
Definition reply9 (a : nat) : nat := nth a [0] 0.
Definition slot9 (a : nat) : nat := nth a [0] 0.
Theorem exhibit_9 : both (deny (Whole 2 1 diff9)) (both (Exposes 2 1 1 diff9 view9)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view9 a) 2) (both (ltN (reply9 a) 1)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff9 (reply9 a) (view9 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 2 1 1 diff9 view9).
  { intros x hx. unfold ltN in hx.
    exists (slot9 x).
    do 1 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 1 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 1 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Lemma lower9_0 : Safe 2 1 0 diff9 Start.
Proof. apply (proj2 (base_law 2 1 diff9 Start)).
  exists 0. split;[unfold ltN;lia|reflexivity]. Qed.
Theorem claim_9 : Minimum 2 1 1 diff9 view9.
Proof. exact (proj2 (positive_law 2 1 0 diff9 view9) (conj (proj1 (proj2 exhibit_9)) lower9_0)). Qed.
Theorem report_4 : both (deny (MayMatch 2 1 zero given4)) (allN (fun r => iffP (Possible 2 1 zero given4 r) (both (ltN zero r) (leN r 1)))).
Proof. split.
  - intro h. apply (proj1 (match_law _ _ _ _) ) in h.
    assert (e : someN (Cost 2 1 (Public zero given4))) by (exists 1,view8;exact claim_8).
    exact (proj2 (find_law _ _ _) e h).
  - destruct (interval_law 2 1 zero given4 ltac:(unfold ltN,zero;lia) ltac:(unfold ltN,zero;lia)) as [u [[w opt] span]].
    pose proof (unique_law _ _ _ _ _ _ _ opt claim_9) as e. unfold eqN in e. subst u. exact span. Qed.

Definition given5 (i b : nat) : bool := nth b (nth i [[false]] []) false.
Definition diff10 : Menu := Public zero given5.
Theorem claim_10 : Whole 1 1 diff10.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 1 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff11 : Menu := Peak 1 zero given5.
Definition view11 (a : nat) : nat := nth a [0] 0.
Definition reply11 (a : nat) : nat := nth a [0] 0.
Definition slot11 (a : nat) : nat := nth a [0] 0.
Theorem exhibit_11 : both (deny (Whole 1 1 diff11)) (both (Exposes 1 1 1 diff11 view11)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view11 a) 1) (both (ltN (reply11 a) 1)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff11 (reply11 a) (view11 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 1 1 1 diff11 view11).
  { intros x hx. unfold ltN in hx.
    exists (slot11 x).
    do 1 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 1 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 1 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Lemma lower11_0 : Safe 1 1 0 diff11 Start.
Proof. apply (proj2 (base_law 1 1 diff11 Start)).
  exists 0. split;[unfold ltN;lia|reflexivity]. Qed.
Theorem claim_11 : Minimum 1 1 1 diff11 view11.
Proof. exact (proj2 (positive_law 1 1 0 diff11 view11) (conj (proj1 (proj2 exhibit_11)) lower11_0)). Qed.
Theorem report_5 : both (MayMatch 1 1 zero given5) (allN (fun r => iffP (Possible 1 1 zero given5 r) (both (ltN zero r) (leN r 1)))).
Proof. split.
  - exact (proj2 (match_law 1 1 zero given5) claim_10).
  - destruct (interval_law 1 1 zero given5 ltac:(unfold ltN,zero;lia) ltac:(unfold ltN,zero;lia)) as [u [[w opt] span]].
    pose proof (unique_law _ _ _ _ _ _ _ opt claim_11) as e. unfold eqN in e. subst u. exact span. Qed.

Definition given6 (i b : nat) : bool := nth b (nth i [[false];[false];[false]] []) false.
Definition diff12 : Menu := Public zero given6.
Theorem claim_12 : Whole 1 3 diff12.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 1 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff13 : Menu := Peak 1 zero given6.
Definition view13 (a : nat) : nat := nth a [0] 0.
Definition reply13 (a : nat) : nat := nth a [0] 0.
Definition slot13 (a : nat) : nat := nth a [0;0;0] 0.
Theorem exhibit_13 : both (deny (Whole 1 3 diff13)) (both (Exposes 1 3 1 diff13 view13)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view13 a) 1) (both (ltN (reply13 a) 3)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff13 (reply13 a) (view13 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 1 3 1 diff13 view13).
  { intros x hx. unfold ltN in hx.
    exists (slot13 x).
    do 3 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 1 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 1 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Lemma lower13_0 : Safe 1 3 0 diff13 Start.
Proof. apply (proj2 (base_law 1 3 diff13 Start)).
  exists 0. split;[unfold ltN;lia|reflexivity]. Qed.
Theorem claim_13 : Minimum 1 3 1 diff13 view13.
Proof. exact (proj2 (positive_law 1 3 0 diff13 view13) (conj (proj1 (proj2 exhibit_13)) lower13_0)). Qed.
Theorem report_6 : both (MayMatch 1 3 zero given6) (allN (fun r => iffP (Possible 1 3 zero given6 r) (both (ltN zero r) (leN r 1)))).
Proof. split.
  - exact (proj2 (match_law 1 3 zero given6) claim_12).
  - destruct (interval_law 1 3 zero given6 ltac:(unfold ltN,zero;lia) ltac:(unfold ltN,zero;lia)) as [u [[w opt] span]].
    pose proof (unique_law _ _ _ _ _ _ _ opt claim_13) as e. unfold eqN in e. subst u. exact span. Qed.

Definition given7 (i b : nat) : bool := nth b (nth i [[false;false];[false;true]] []) false.
Definition diff14 : Menu := Public zero given7.
Theorem claim_14 : Whole 2 2 diff14.
Proof. exists 0. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 2 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff15 : Menu := Peak 2 zero given7.
Definition view15 (a : nat) : nat := nth a [0;1] 0.
Definition reply15 (a : nat) : nat := nth a [0;1] 0.
Definition slot15 (a : nat) : nat := nth a [0;1] 0.
Theorem exhibit_15 : both (deny (Whole 2 2 diff15)) (both (Exposes 2 2 2 diff15 view15)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view15 a) 2) (both (ltN (reply15 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff15 (reply15 a) (view15 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 2 2 2 diff15 view15).
  { intros x hx. unfold ltN in hx.
    exists (slot15 x).
    do 2 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool15_1 : Pool := After diff15 Start 0.
Lemma lower15_1 : Safe 2 2 0 diff15 pool15_1.
Proof. apply (proj2 (base_law 2 2 diff15 pool15_1)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower15_0 : Safe 2 2 1 diff15 Start.
Proof. apply (proj2 (choice_law 2 2 0 diff15 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[exact lower15_1|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Theorem claim_15 : Minimum 2 2 2 diff15 view15.
Proof. exact (proj2 (positive_law 2 2 1 diff15 view15) (conj (proj1 (proj2 exhibit_15)) lower15_0)). Qed.
Theorem report_7 : both (MayMatch 2 2 zero given7) (allN (fun r => iffP (Possible 2 2 zero given7 r) (both (ltN zero r) (leN r 2)))).
Proof. split.
  - exact (proj2 (match_law 2 2 zero given7) claim_14).
  - destruct (interval_law 2 2 zero given7 ltac:(unfold ltN,zero;lia) ltac:(unfold ltN,zero;lia)) as [u [[w opt] span]].
    pose proof (unique_law _ _ _ _ _ _ _ opt claim_15) as e. unfold eqN in e. subst u. exact span. Qed.

Definition given8 (i b : nat) : bool := nth b (nth i [[false;true;false;true;true];[false;false;false;false;false];[false;true;true;false;true]] []) false.
Definition diff16 : Menu := Public zero given8.
Theorem claim_16 : Whole 5 3 diff16.
Proof. exists 1. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 5 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff17 : Menu := Peak 5 zero given8.
Definition view17 (a : nat) : nat := nth a [0;1] 0.
Definition reply17 (a : nat) : nat := nth a [1;0] 0.
Definition slot17 (a : nat) : nat := nth a [1;0;1] 0.
Theorem exhibit_17 : both (deny (Whole 5 3 diff17)) (both (Exposes 5 3 2 diff17 view17)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view17 a) 5) (both (ltN (reply17 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff17 (reply17 a) (view17 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 5 3 2 diff17 view17).
  { intros x hx. unfold ltN in hx.
    exists (slot17 x).
    do 3 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 2 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 2 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool17_2 : Pool := After diff17 Start 1.
Definition pool17_8 : Pool := After diff17 Start 3.
Definition pool17_16 : Pool := After diff17 Start 4.
Lemma lower17_16 : Safe 5 3 0 diff17 pool17_16.
Proof. apply (proj2 (base_law 5 3 diff17 pool17_16)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower17_8 : Safe 5 3 0 diff17 pool17_8.
Proof. apply (proj2 (base_law 5 3 diff17 pool17_8)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower17_2 : Safe 5 3 0 diff17 pool17_2.
Proof. apply (proj2 (base_law 5 3 diff17 pool17_2)).
  exists 1. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower17_0 : Safe 5 3 1 diff17 Start.
Proof. apply (proj2 (choice_law 5 3 0 diff17 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower17_2|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower17_8|].
  destruct x as [|x];[exact lower17_16|].
  lia. Qed.
Theorem claim_17 : Minimum 5 3 2 diff17 view17.
Proof. exact (proj2 (positive_law 5 3 1 diff17 view17) (conj (proj1 (proj2 exhibit_17)) lower17_0)). Qed.
Theorem report_8 : both (MayMatch 5 3 zero given8) (allN (fun r => iffP (Possible 5 3 zero given8 r) (both (ltN zero r) (leN r 2)))).
Proof. split.
  - exact (proj2 (match_law 5 3 zero given8) claim_16).
  - destruct (interval_law 5 3 zero given8 ltac:(unfold ltN,zero;lia) ltac:(unfold ltN,zero;lia)) as [u [[w opt] span]].
    pose proof (unique_law _ _ _ _ _ _ _ opt claim_17) as e. unfold eqN in e. subst u. exact span. Qed.

Definition given9 (i b : nat) : bool := nth b (nth i [[false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]] []) false.
Definition diff18 : Menu := Public zero given9.
Theorem claim_18 : Whole 17 17 diff18.
Proof. exists 16. split;[unfold ltN;lia|]. intros b h. unfold ltN in h.
  do 17 (destruct b as [|b];[reflexivity|]).
  lia. Qed.

Definition diff19 : Menu := Peak 17 zero given9.
Definition view19 (a : nat) : nat := nth a [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Definition reply19 (a : nat) : nat := nth a [16;0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15] 0.
Definition slot19 (a : nat) : nat := nth a [1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;0] 0.
Theorem exhibit_19 : both (deny (Whole 17 17 diff19)) (both (Exposes 17 17 17 diff19 view19)
    (allN (fun a => implies (ltN a 17)
      (both (ltN (view19 a) 17) (both (ltN (reply19 a) 17)
        (allN (fun b => implies (ltN b 17)
          (eqB (diff19 (reply19 a) (view19 b)) (sameN a b))))))))).
Proof. assert (fail : Exposes 17 17 17 diff19 view19).
  { intros x hx. unfold ltN in hx.
    exists (slot19 x).
    do 17 (destruct x as [|x];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|reflexivity]]|]).
    lia. }
  split.
  - intros [i [hi yes]]. destruct (fail i hi) as [a [_ [ha e]]].
    specialize (yes _ ha). unfold eqB,off in yes. unfold Miss,eqB,lit in e. congruence.
  - split;[exact fail|]. intros a ha. unfold ltN in ha.
    do 17 (destruct a as [|a];[split;[apply Nat.ltb_lt;reflexivity|split;[apply Nat.ltb_lt;reflexivity|]];
      intros b hb; unfold ltN in hb;do 17 (destruct b as [|b];[reflexivity|]);lia|]).
    lia. Qed.
Definition pool19_2 : Pool := After diff19 Start 1.
Definition pool19_6 : Pool := After diff19 pool19_2 2.
Definition pool19_14 : Pool := After diff19 pool19_6 3.
Definition pool19_30 : Pool := After diff19 pool19_14 4.
Definition pool19_62 : Pool := After diff19 pool19_30 5.
Definition pool19_126 : Pool := After diff19 pool19_62 6.
Definition pool19_254 : Pool := After diff19 pool19_126 7.
Definition pool19_510 : Pool := After diff19 pool19_254 8.
Definition pool19_1022 : Pool := After diff19 pool19_510 9.
Definition pool19_2046 : Pool := After diff19 pool19_1022 10.
Definition pool19_4094 : Pool := After diff19 pool19_2046 11.
Definition pool19_8190 : Pool := After diff19 pool19_4094 12.
Definition pool19_16382 : Pool := After diff19 pool19_8190 13.
Definition pool19_32766 : Pool := After diff19 pool19_16382 14.
Definition pool19_65534 : Pool := After diff19 pool19_32766 15.
Definition pool19_131070 : Pool := After diff19 pool19_65534 16.
Lemma lower19_131070 : Safe 17 17 0 diff19 pool19_131070.
Proof. apply (proj2 (base_law 17 17 diff19 pool19_131070)).
  exists 16. split;[unfold ltN;lia|reflexivity]. Qed.
Lemma lower19_65534 : Safe 17 17 1 diff19 pool19_65534.
Proof. apply (proj2 (choice_law 17 17 0 diff19 pool19_65534)).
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
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_131070|].
  lia. Qed.
Lemma lower19_32766 : Safe 17 17 2 diff19 pool19_32766.
Proof. apply (proj2 (choice_law 17 17 1 diff19 pool19_32766)).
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
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_65534|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower19_16382 : Safe 17 17 3 diff19 pool19_16382.
Proof. apply (proj2 (choice_law 17 17 2 diff19 pool19_16382)).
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
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_32766|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower19_8190 : Safe 17 17 4 diff19 pool19_8190.
Proof. apply (proj2 (choice_law 17 17 3 diff19 pool19_8190)).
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
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_16382|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower19_4094 : Safe 17 17 5 diff19 pool19_4094.
Proof. apply (proj2 (choice_law 17 17 4 diff19 pool19_4094)).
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
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_8190|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower19_2046 : Safe 17 17 6 diff19 pool19_2046.
Proof. apply (proj2 (choice_law 17 17 5 diff19 pool19_2046)).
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
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_4094|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower19_1022 : Safe 17 17 7 diff19 pool19_1022.
Proof. apply (proj2 (choice_law 17 17 6 diff19 pool19_1022)).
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
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_2046|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower19_510 : Safe 17 17 8 diff19 pool19_510.
Proof. apply (proj2 (choice_law 17 17 7 diff19 pool19_510)).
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
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_1022|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower19_254 : Safe 17 17 9 diff19 pool19_254.
Proof. apply (proj2 (choice_law 17 17 8 diff19 pool19_254)).
  exists 7. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_510|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  lia. Qed.
Lemma lower19_126 : Safe 17 17 10 diff19 pool19_126.
Proof. apply (proj2 (choice_law 17 17 9 diff19 pool19_126)).
  exists 6. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_254|].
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
Lemma lower19_62 : Safe 17 17 11 diff19 pool19_62.
Proof. apply (proj2 (choice_law 17 17 10 diff19 pool19_62)).
  exists 5. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_126|].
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
Lemma lower19_30 : Safe 17 17 12 diff19 pool19_30.
Proof. apply (proj2 (choice_law 17 17 11 diff19 pool19_30)).
  exists 4. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_62|].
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
Lemma lower19_14 : Safe 17 17 13 diff19 pool19_14.
Proof. apply (proj2 (choice_law 17 17 12 diff19 pool19_14)).
  exists 3. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_30|].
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
Lemma lower19_6 : Safe 17 17 14 diff19 pool19_6.
Proof. apply (proj2 (choice_law 17 17 13 diff19 pool19_6)).
  exists 2. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_14|].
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
Lemma lower19_2 : Safe 17 17 15 diff19 pool19_2.
Proof. apply (proj2 (choice_law 17 17 14 diff19 pool19_2)).
  exists 1. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_6|].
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
Lemma lower19_0 : Safe 17 17 16 diff19 Start.
Proof. apply (proj2 (choice_law 17 17 15 diff19 Start)).
  exists 0. split;[split;[unfold ltN;lia|reflexivity]|].
  intros x hx hit. unfold ltN in hx.
  destruct x as [|x];[discriminate hit|].
  destruct x as [|x];[exact lower19_2|].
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
Theorem claim_19 : Minimum 17 17 17 diff19 view19.
Proof. exact (proj2 (positive_law 17 17 16 diff19 view19) (conj (proj1 (proj2 exhibit_19)) lower19_0)). Qed.
Theorem report_9 : both (MayMatch 17 17 zero given9) (allN (fun r => iffP (Possible 17 17 zero given9 r) (both (ltN zero r) (leN r 17)))).
Proof. split.
  - exact (proj2 (match_law 17 17 zero given9) claim_18).
  - destruct (interval_law 17 17 zero given9 ltac:(unfold ltN,zero;lia) ltac:(unfold ltN,zero;lia)) as [u [[w opt] span]].
    pose proof (unique_law _ _ _ _ _ _ _ opt claim_19) as e. unfold eqN in e. subst u. exact span. Qed.
