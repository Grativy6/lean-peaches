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
