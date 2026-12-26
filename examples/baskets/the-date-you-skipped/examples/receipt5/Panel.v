From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar Exceptions.

Definition input0 (k : nat) : nat := nth k [0;1;1;1;1;1] 0.
Definition script0 (k a : nat) : bool := nth a (nth k [[true;true;true;true;true];[true;false;false;false;false];[false;true;false;false;false];[false;false;true;false;false];[false;false;false;true;false];[false;false;false;false;true]] []) false.
Definition menu0 : Scope := fun j r => exists k,k<6 /\ j=input0 k /\ r=script0 k.
Lemma fail_0_all : ~Alternative 5 5 allOn menu0 (input0 0) (script0 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u].
  { assert (wk : Watched 5 allOn 0) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input0 0) (input0 1) (script0 0 0) (script0 1 0) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 0 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 5 allOn 1) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input0 0) (input0 2) (script0 0 1) (script0 2 1) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 1 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 5 allOn 2) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input0 0) (input0 3) (script0 0 2) (script0 3 2) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 2 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 5 allOn 3) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input0 0) (input0 4) (script0 0 3) (script0 4 3) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 3 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 5 allOn 4) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input0 0) (input0 5) (script0 0 4) (script0 5 4) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 4 wk)) as [x y].
    discriminate y. }
  lia. Qed.
Lemma pass_0_0 : Alternative 5 5 (Skip 0) menu0 (input0 0) (script0 0).
Proof. assert (hi : input0 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input0 1<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input0 0<>input0 1) by discriminate.
  assert (wk : Watched 5 (Skip 0) 1) by (split;[unfold ltN;lia|reflexivity]).
  exists (input0 1). split;[exact hj|]. split;[exact diff|]. exists (script0 1).
  split;[exists 1;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 5 (Skip 0) 1 (input0 0) (script0 0) (input0 1) (script0 1) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_0_1 : Alternative 5 5 (Skip 1) menu0 (input0 0) (script0 0).
Proof. assert (hi : input0 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input0 2<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input0 0<>input0 2) by discriminate.
  assert (wk : Watched 5 (Skip 1) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input0 2). split;[exact hj|]. split;[exact diff|]. exists (script0 2).
  split;[exists 2;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 5 (Skip 1) 0 (input0 0) (script0 0) (input0 2) (script0 2) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_0_2 : Alternative 5 5 (Skip 2) menu0 (input0 0) (script0 0).
Proof. assert (hi : input0 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input0 3<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input0 0<>input0 3) by discriminate.
  assert (wk : Watched 5 (Skip 2) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input0 3). split;[exact hj|]. split;[exact diff|]. exists (script0 3).
  split;[exists 3;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 5 (Skip 2) 0 (input0 0) (script0 0) (input0 3) (script0 3) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_0_3 : Alternative 5 5 (Skip 3) menu0 (input0 0) (script0 0).
Proof. assert (hi : input0 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input0 4<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input0 0<>input0 4) by discriminate.
  assert (wk : Watched 5 (Skip 3) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input0 4). split;[exact hj|]. split;[exact diff|]. exists (script0 4).
  split;[exists 4;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 5 (Skip 3) 0 (input0 0) (script0 0) (input0 4) (script0 4) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_0_4 : Alternative 5 5 (Skip 4) menu0 (input0 0) (script0 0).
Proof. assert (hi : input0 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input0 5<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input0 0<>input0 5) by discriminate.
  assert (wk : Watched 5 (Skip 4) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input0 5). split;[exact hj|]. split;[exact diff|]. exists (script0 5).
  split;[exists 5;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 5 (Skip 4) 0 (input0 0) (script0 0) (input0 5) (script0 5) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Theorem claim_0 : Trap 5 5 menu0 (input0 0) (script0 0).
Proof. split;[|exact fail_0_all]. intros u hu. unfold ltN in hu.
  destruct u as [|u];[exact pass_0_0|].
  destruct u as [|u];[exact pass_0_1|].
  destruct u as [|u];[exact pass_0_2|].
  destruct u as [|u];[exact pass_0_3|].
  destruct u as [|u];[exact pass_0_4|].
  lia. Qed.
