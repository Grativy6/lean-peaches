From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar Exceptions.

Definition input0 (k : nat) : nat := nth k [1;0;1;1] 0.
Definition script0 (k a : nat) : bool := nth a (nth k [[true;false;false];[true;true;true];[false;true;false];[false;false;true]] []) false.
Definition menu0 : Scope := fun j r => exists k,k<4 /\ j=input0 k /\ r=script0 k.
Lemma fail_0_all : ~Alternative 5 3 allOn menu0 (input0 0) (script0 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u].
  { assert (wk : Watched 3 allOn 0) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input0 0) (input0 1) (script0 0 0) (script0 1 0) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 0 wk)) as [x y].
    discriminate x. }
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u];[exact (d eq_refl)|].
  lia. Qed.
Lemma pass_0_0 : Alternative 5 3 (Skip 0) menu0 (input0 0) (script0 0).
Proof. assert (hi : input0 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input0 1<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input0 0<>input0 1) by discriminate.
  assert (wk : Watched 3 (Skip 0) 1) by (split;[unfold ltN;lia|reflexivity]).
  exists (input0 1). split;[exact hj|]. split;[exact diff|]. exists (script0 1).
  split;[exists 1;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 3 (Skip 0) 1 (input0 0) (script0 0) (input0 1) (script0 1) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma fail_0_1 : ~Alternative 5 3 (Skip 1) menu0 (input0 0) (script0 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u].
  { assert (wk : Watched 3 (Skip 1) 0) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input0 0) (input0 1) (script0 0 0) (script0 1 0) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 0 wk)) as [x y].
    discriminate x. }
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u];[exact (d eq_refl)|].
  lia. Qed.
Lemma fail_0_2 : ~Alternative 5 3 (Skip 2) menu0 (input0 0) (script0 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u].
  { assert (wk : Watched 3 (Skip 2) 0) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input0 0) (input0 1) (script0 0 0) (script0 1 0) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 0 wk)) as [x y].
    discriminate x. }
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u];[exact (d eq_refl)|].
  lia. Qed.
Theorem claim_0 : both (deny (Alternative 5 3 allOn menu0 (input0 0) (script0 0))) (deny (Alternative 5 3 (Skip 1) menu0 (input0 0) (script0 0))).
Proof. exact (conj fail_0_all fail_0_1). Qed.
