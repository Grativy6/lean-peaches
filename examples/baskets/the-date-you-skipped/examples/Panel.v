From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar Exceptions.

Definition input0 (k : nat) : nat := nth k [0;1;2] 0.
Definition script0 (k a : nat) : bool := nth a (nth k [[true;false];[false;false];[true;true]] []) false.
Definition menu0 : Scope := fun j r => exists k,k<3 /\ j=input0 k /\ r=script0 k.
Lemma fail_0_all : ~Alternative 3 2 allOn menu0 (input0 0) (script0 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u].
  { assert (wk : Watched 2 allOn 1) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 3 (input0 0) (input0 1) (script0 0 1) (script0 1 1) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 1 wk)) as [x y].
    discriminate x. }
  destruct u as [|u].
  { assert (wk : Watched 2 allOn 0) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 3 (input0 0) (input0 2) (script0 0 0) (script0 2 0) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 0 wk)) as [x y].
    discriminate x. }
  lia. Qed.
Lemma pass_0_0 : Alternative 3 2 (Skip 0) menu0 (input0 0) (script0 0).
Proof. assert (hi : input0 0<3) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input0 2<3) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input0 0<>input0 2) by discriminate.
  assert (wk : Watched 2 (Skip 0) 1) by (split;[unfold ltN;lia|reflexivity]).
  exists (input0 2). split;[exact hj|]. split;[exact diff|]. exists (script0 2).
  split;[exists 2;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 3 2 (Skip 0) 1 (input0 0) (script0 0) (input0 2) (script0 2) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_0_1 : Alternative 3 2 (Skip 1) menu0 (input0 0) (script0 0).
Proof. assert (hi : input0 0<3) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input0 1<3) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input0 0<>input0 1) by discriminate.
  assert (wk : Watched 2 (Skip 1) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input0 1). split;[exact hj|]. split;[exact diff|]. exists (script0 1).
  split;[exists 1;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 3 2 (Skip 1) 0 (input0 0) (script0 0) (input0 1) (script0 1) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Theorem claim_0 : Trap 3 2 menu0 (input0 0) (script0 0).
Proof. split;[|exact fail_0_all]. intros u hu. unfold ltN in hu.
  destruct u as [|u];[exact pass_0_0|].
  destruct u as [|u];[exact pass_0_1|].
  lia. Qed.

Definition input1 (k : nat) : nat := nth k [0;1;1] 0.
Definition script1 (k a : nat) : bool := nth a (nth k [[true;true];[false;false];[false;true]] []) false.
Definition menu1 : Scope := fun j r => exists k,k<3 /\ j=input1 k /\ r=script1 k.
Lemma pass_1_all : Alternative 3 2 allOn menu1 (input1 0) (script1 0).
Proof. assert (hi : input1 0<3) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input1 1<3) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input1 0<>input1 1) by discriminate.
  assert (wk : Watched 2 allOn 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input1 1). split;[exact hj|]. split;[exact diff|]. exists (script1 1).
  split;[exists 1;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 3 2 allOn 0 (input1 0) (script1 0) (input1 1) (script1 1) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Theorem claim_1 : Alternative 3 2 allOn menu1 (input1 0) (script1 0).
Proof. exact pass_1_all. Qed.

Definition input2 (k : nat) : nat := nth k [0;1;1;1;1] 0.
Definition script2 (k a : nat) : bool := nth a (nth k [[true;true;true];[false;true;false];[true;false;false];[false;true;false];[false;false;true]] []) false.
Definition menu2 : Scope := fun j r => exists k,k<5 /\ j=input2 k /\ r=script2 k.
Lemma fail_2_all : ~Alternative 5 3 allOn menu2 (input2 0) (script2 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u].
  { assert (wk : Watched 3 allOn 1) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input2 0) (input2 1) (script2 0 1) (script2 1 1) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 1 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 3 allOn 0) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input2 0) (input2 2) (script2 0 0) (script2 2 0) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 0 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 3 allOn 1) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input2 0) (input2 3) (script2 0 1) (script2 3 1) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 1 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 3 allOn 2) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input2 0) (input2 4) (script2 0 2) (script2 4 2) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 2 wk)) as [x y].
    discriminate y. }
  lia. Qed.
Lemma pass_2_0 : Alternative 5 3 (Skip 0) menu2 (input2 0) (script2 0).
Proof. assert (hi : input2 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input2 2<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input2 0<>input2 2) by discriminate.
  assert (wk : Watched 3 (Skip 0) 1) by (split;[unfold ltN;lia|reflexivity]).
  exists (input2 2). split;[exact hj|]. split;[exact diff|]. exists (script2 2).
  split;[exists 2;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 3 (Skip 0) 1 (input2 0) (script2 0) (input2 2) (script2 2) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_2_1 : Alternative 5 3 (Skip 1) menu2 (input2 0) (script2 0).
Proof. assert (hi : input2 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input2 1<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input2 0<>input2 1) by discriminate.
  assert (wk : Watched 3 (Skip 1) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input2 1). split;[exact hj|]. split;[exact diff|]. exists (script2 1).
  split;[exists 1;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 3 (Skip 1) 0 (input2 0) (script2 0) (input2 1) (script2 1) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_2_2 : Alternative 5 3 (Skip 2) menu2 (input2 0) (script2 0).
Proof. assert (hi : input2 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input2 4<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input2 0<>input2 4) by discriminate.
  assert (wk : Watched 3 (Skip 2) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input2 4). split;[exact hj|]. split;[exact diff|]. exists (script2 4).
  split;[exists 4;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 3 (Skip 2) 0 (input2 0) (script2 0) (input2 4) (script2 4) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Theorem claim_2 : Trap 5 3 menu2 (input2 0) (script2 0).
Proof. split;[|exact fail_2_all]. intros u hu. unfold ltN in hu.
  destruct u as [|u];[exact pass_2_0|].
  destruct u as [|u];[exact pass_2_1|].
  destruct u as [|u];[exact pass_2_2|].
  lia. Qed.

Definition input3 (k : nat) : nat := nth k [0;0;4;1;1] 0.
Definition script3 (k a : nat) : bool := nth a (nth k [[true;true;true];[true;true;true];[true;true;false];[false;false;true];[false;true;false]] []) false.
Definition menu3 : Scope := fun j r => exists k,k<5 /\ j=input3 k /\ r=script3 k.
Lemma fail_3_all : ~Alternative 5 3 allOn menu3 (input3 0) (script3 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u].
  { assert (wk : Watched 3 allOn 0) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input3 0) (input3 2) (script3 0 0) (script3 2 0) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 0 wk)) as [x y].
    discriminate x. }
  destruct u as [|u].
  { assert (wk : Watched 3 allOn 2) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input3 0) (input3 3) (script3 0 2) (script3 3 2) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 2 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 3 allOn 1) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input3 0) (input3 4) (script3 0 1) (script3 4 1) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 1 wk)) as [x y].
    discriminate y. }
  lia. Qed.
Lemma fail_3_0 : ~Alternative 5 3 (Skip 0) menu3 (input3 0) (script3 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u].
  { assert (wk : Watched 3 (Skip 0) 1) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input3 0) (input3 2) (script3 0 1) (script3 2 1) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 1 wk)) as [x y].
    discriminate x. }
  destruct u as [|u].
  { assert (wk : Watched 3 (Skip 0) 2) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input3 0) (input3 3) (script3 0 2) (script3 3 2) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 2 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 3 (Skip 0) 1) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input3 0) (input3 4) (script3 0 1) (script3 4 1) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 1 wk)) as [x y].
    discriminate y. }
  lia. Qed.
Lemma pass_3_1 : Alternative 5 3 (Skip 1) menu3 (input3 0) (script3 0).
Proof. assert (hi : input3 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input3 4<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input3 0<>input3 4) by discriminate.
  assert (wk : Watched 3 (Skip 1) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input3 4). split;[exact hj|]. split;[exact diff|]. exists (script3 4).
  split;[exists 4;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 3 (Skip 1) 0 (input3 0) (script3 0) (input3 4) (script3 4) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_3_2 : Alternative 5 3 (Skip 2) menu3 (input3 0) (script3 0).
Proof. assert (hi : input3 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input3 3<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input3 0<>input3 3) by discriminate.
  assert (wk : Watched 3 (Skip 2) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input3 3). split;[exact hj|]. split;[exact diff|]. exists (script3 3).
  split;[exists 3;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 3 (Skip 2) 0 (input3 0) (script3 0) (input3 3) (script3 3) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Theorem claim_3 : both (deny (Alternative 5 3 allOn menu3 (input3 0) (script3 0))) (deny (Alternative 5 3 (Skip 0) menu3 (input3 0) (script3 0))).
Proof. exact (conj fail_3_all fail_3_0). Qed.

Definition input4 (k : nat) : nat := nth k [1;0;2] 0.
Definition script4 (k a : nat) : bool := nth a (nth k [[true;true;false];[false;false;false];[false;false;true]] []) false.
Definition menu4 : Scope := fun j r => exists k,k<3 /\ j=input4 k /\ r=script4 k.
Lemma fail_4_all : ~Alternative 3 3 allOn menu4 (input4 0) (script4 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u].
  { assert (wk : Watched 3 allOn 0) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 3 (input4 0) (input4 1) (script4 0 0) (script4 1 0) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 0 wk)) as [x y].
    discriminate x. }
  destruct u as [|u].
  { assert (wk : Watched 3 allOn 2) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 3 (input4 0) (input4 2) (script4 0 2) (script4 2 2) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 2 wk)) as [x y].
    discriminate x. }
  lia. Qed.
Lemma fail_4_0 : ~Alternative 3 3 (Skip 0) menu4 (input4 0) (script4 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u].
  { assert (wk : Watched 3 (Skip 0) 1) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 3 (input4 0) (input4 1) (script4 0 1) (script4 1 1) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 1 wk)) as [x y].
    discriminate x. }
  destruct u as [|u].
  { assert (wk : Watched 3 (Skip 0) 2) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 3 (input4 0) (input4 2) (script4 0 2) (script4 2 2) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 2 wk)) as [x y].
    discriminate x. }
  lia. Qed.
Lemma fail_4_1 : ~Alternative 3 3 (Skip 1) menu4 (input4 0) (script4 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u].
  { assert (wk : Watched 3 (Skip 1) 0) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 3 (input4 0) (input4 1) (script4 0 0) (script4 1 0) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 0 wk)) as [x y].
    discriminate x. }
  destruct u as [|u].
  { assert (wk : Watched 3 (Skip 1) 2) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 3 (input4 0) (input4 2) (script4 0 2) (script4 2 2) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 2 wk)) as [x y].
    discriminate x. }
  lia. Qed.
Lemma pass_4_2 : Alternative 3 3 (Skip 2) menu4 (input4 0) (script4 0).
Proof. assert (hi : input4 0<3) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input4 2<3) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input4 0<>input4 2) by discriminate.
  assert (wk : Watched 3 (Skip 2) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input4 2). split;[exact hj|]. split;[exact diff|]. exists (script4 2).
  split;[exists 2;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 3 3 (Skip 2) 0 (input4 0) (script4 0) (input4 2) (script4 2) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Theorem claim_4 : both (deny (Alternative 3 3 allOn menu4 (input4 0) (script4 0))) (deny (Alternative 3 3 (Skip 0) menu4 (input4 0) (script4 0))).
Proof. exact (conj fail_4_all fail_4_0). Qed.

Definition input5 (k : nat) : nat := nth k [0;1;1;1] 0.
Definition script5 (k a : nat) : bool := nth a (nth k [[true;true;true];[false;true;false];[false;false;true];[false;false;false]] []) false.
Definition menu5 : Scope := fun j r => exists k,k<4 /\ j=input5 k /\ r=script5 k.
Lemma pass_5_all : Alternative 5 3 allOn menu5 (input5 0) (script5 0).
Proof. assert (hi : input5 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input5 3<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input5 0<>input5 3) by discriminate.
  assert (wk : Watched 3 allOn 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input5 3). split;[exact hj|]. split;[exact diff|]. exists (script5 3).
  split;[exists 3;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 3 allOn 0 (input5 0) (script5 0) (input5 3) (script5 3) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Theorem claim_5 : Alternative 5 3 allOn menu5 (input5 0) (script5 0).
Proof. exact pass_5_all. Qed.

Definition input6 (k : nat) : nat := nth k [0] 0.
Definition script6 (k a : nat) : bool := nth a (nth k [[true;true]] []) false.
Definition menu6 : Scope := fun j r => exists k,k<1 /\ j=input6 k /\ r=script6 k.
Lemma fail_6_all : ~Alternative 5 2 allOn menu6 (input6 0) (script6 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  lia. Qed.
Lemma fail_6_0 : ~Alternative 5 2 (Skip 0) menu6 (input6 0) (script6 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  lia. Qed.
Lemma fail_6_1 : ~Alternative 5 2 (Skip 1) menu6 (input6 0) (script6 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  lia. Qed.
Theorem claim_6 : both (deny (Alternative 5 2 allOn menu6 (input6 0) (script6 0))) (deny (Alternative 5 2 (Skip 0) menu6 (input6 0) (script6 0))).
Proof. exact (conj fail_6_all fail_6_0). Qed.

Definition input7 (k : nat) : nat := nth k [0;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1] 0.
Definition script7 (k a : nat) : bool := nth a (nth k [[true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true];[true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false];[false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]] []) false.
Definition menu7 : Scope := fun j r => exists k,k<18 /\ j=input7 k /\ r=script7 k.
Lemma fail_7_all : ~Alternative 5 17 allOn menu7 (input7 0) (script7 0).
Proof. intros [j [hj [d [r [[u [hk [jx rx]]] c]]]]]. subst j. subst r.
  destruct u as [|u];[exact (d eq_refl)|].
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 0) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 1) (script7 0 0) (script7 1 0) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 0 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 1) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 2) (script7 0 1) (script7 2 1) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 1 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 2) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 3) (script7 0 2) (script7 3 2) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 2 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 3) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 4) (script7 0 3) (script7 4 3) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 3 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 4) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 5) (script7 0 4) (script7 5 4) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 4 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 5) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 6) (script7 0 5) (script7 6 5) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 5 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 6) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 7) (script7 0 6) (script7 7 6) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 6 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 7) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 8) (script7 0 7) (script7 8 7) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 7 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 8) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 9) (script7 0 8) (script7 9 8) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 8 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 9) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 10) (script7 0 9) (script7 10 9) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 9 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 10) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 11) (script7 0 10) (script7 11 10) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 10 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 11) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 12) (script7 0 11) (script7 12 11) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 11 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 12) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 13) (script7 0 12) (script7 13 12) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 12 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 13) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 14) (script7 0 13) (script7 14 13) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 13 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 14) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 15) (script7 0 14) (script7 15 14) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 14 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 15) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 16) (script7 0 15) (script7 16 15) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 15 wk)) as [x y].
    discriminate y. }
  destruct u as [|u].
  { assert (wk : Watched 17 allOn 16) by (split;[unfold ltN;lia|reflexivity]).
    destruct (proj1 (edge_law 5 (input7 0) (input7 17) (script7 0 16) (script7 17 16) ltac:(unfold leN,three;lia) ltac:(unfold ltN;apply Nat.ltb_lt;reflexivity) hj d) (c 16 wk)) as [x y].
    discriminate y. }
  lia. Qed.
Lemma pass_7_0 : Alternative 5 17 (Skip 0) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 1<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 1) by discriminate.
  assert (wk : Watched 17 (Skip 0) 1) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 1). split;[exact hj|]. split;[exact diff|]. exists (script7 1).
  split;[exists 1;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 0) 1 (input7 0) (script7 0) (input7 1) (script7 1) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_1 : Alternative 5 17 (Skip 1) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 2<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 2) by discriminate.
  assert (wk : Watched 17 (Skip 1) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 2). split;[exact hj|]. split;[exact diff|]. exists (script7 2).
  split;[exists 2;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 1) 0 (input7 0) (script7 0) (input7 2) (script7 2) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_2 : Alternative 5 17 (Skip 2) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 3<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 3) by discriminate.
  assert (wk : Watched 17 (Skip 2) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 3). split;[exact hj|]. split;[exact diff|]. exists (script7 3).
  split;[exists 3;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 2) 0 (input7 0) (script7 0) (input7 3) (script7 3) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_3 : Alternative 5 17 (Skip 3) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 4<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 4) by discriminate.
  assert (wk : Watched 17 (Skip 3) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 4). split;[exact hj|]. split;[exact diff|]. exists (script7 4).
  split;[exists 4;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 3) 0 (input7 0) (script7 0) (input7 4) (script7 4) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_4 : Alternative 5 17 (Skip 4) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 5<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 5) by discriminate.
  assert (wk : Watched 17 (Skip 4) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 5). split;[exact hj|]. split;[exact diff|]. exists (script7 5).
  split;[exists 5;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 4) 0 (input7 0) (script7 0) (input7 5) (script7 5) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_5 : Alternative 5 17 (Skip 5) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 6<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 6) by discriminate.
  assert (wk : Watched 17 (Skip 5) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 6). split;[exact hj|]. split;[exact diff|]. exists (script7 6).
  split;[exists 6;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 5) 0 (input7 0) (script7 0) (input7 6) (script7 6) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_6 : Alternative 5 17 (Skip 6) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 7<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 7) by discriminate.
  assert (wk : Watched 17 (Skip 6) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 7). split;[exact hj|]. split;[exact diff|]. exists (script7 7).
  split;[exists 7;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 6) 0 (input7 0) (script7 0) (input7 7) (script7 7) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_7 : Alternative 5 17 (Skip 7) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 8<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 8) by discriminate.
  assert (wk : Watched 17 (Skip 7) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 8). split;[exact hj|]. split;[exact diff|]. exists (script7 8).
  split;[exists 8;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 7) 0 (input7 0) (script7 0) (input7 8) (script7 8) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_8 : Alternative 5 17 (Skip 8) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 9<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 9) by discriminate.
  assert (wk : Watched 17 (Skip 8) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 9). split;[exact hj|]. split;[exact diff|]. exists (script7 9).
  split;[exists 9;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 8) 0 (input7 0) (script7 0) (input7 9) (script7 9) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_9 : Alternative 5 17 (Skip 9) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 10<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 10) by discriminate.
  assert (wk : Watched 17 (Skip 9) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 10). split;[exact hj|]. split;[exact diff|]. exists (script7 10).
  split;[exists 10;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 9) 0 (input7 0) (script7 0) (input7 10) (script7 10) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_10 : Alternative 5 17 (Skip 10) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 11<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 11) by discriminate.
  assert (wk : Watched 17 (Skip 10) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 11). split;[exact hj|]. split;[exact diff|]. exists (script7 11).
  split;[exists 11;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 10) 0 (input7 0) (script7 0) (input7 11) (script7 11) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_11 : Alternative 5 17 (Skip 11) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 12<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 12) by discriminate.
  assert (wk : Watched 17 (Skip 11) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 12). split;[exact hj|]. split;[exact diff|]. exists (script7 12).
  split;[exists 12;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 11) 0 (input7 0) (script7 0) (input7 12) (script7 12) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_12 : Alternative 5 17 (Skip 12) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 13<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 13) by discriminate.
  assert (wk : Watched 17 (Skip 12) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 13). split;[exact hj|]. split;[exact diff|]. exists (script7 13).
  split;[exists 13;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 12) 0 (input7 0) (script7 0) (input7 13) (script7 13) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_13 : Alternative 5 17 (Skip 13) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 14<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 14) by discriminate.
  assert (wk : Watched 17 (Skip 13) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 14). split;[exact hj|]. split;[exact diff|]. exists (script7 14).
  split;[exists 14;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 13) 0 (input7 0) (script7 0) (input7 14) (script7 14) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_14 : Alternative 5 17 (Skip 14) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 15<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 15) by discriminate.
  assert (wk : Watched 17 (Skip 14) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 15). split;[exact hj|]. split;[exact diff|]. exists (script7 15).
  split;[exists 15;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 14) 0 (input7 0) (script7 0) (input7 15) (script7 15) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_15 : Alternative 5 17 (Skip 15) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 16<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 16) by discriminate.
  assert (wk : Watched 17 (Skip 15) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 16). split;[exact hj|]. split;[exact diff|]. exists (script7 16).
  split;[exists 16;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 15) 0 (input7 0) (script7 0) (input7 16) (script7 16) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Lemma pass_7_16 : Alternative 5 17 (Skip 16) menu7 (input7 0) (script7 0).
Proof. assert (hi : input7 0<5) by (apply Nat.ltb_lt;reflexivity).
  assert (hj : input7 17<5) by (apply Nat.ltb_lt;reflexivity).
  assert (diff : input7 0<>input7 17) by discriminate.
  assert (wk : Watched 17 (Skip 16) 0) by (split;[unfold ltN;lia|reflexivity]).
  exists (input7 17). split;[exact hj|]. split;[exact diff|]. exists (script7 17).
  split;[exists 17;split;[lia|split;reflexivity]|].
  apply (proj2 (trace_law 5 17 (Skip 16) 0 (input7 0) (script7 0) (input7 17) (script7 17) ltac:(unfold leN,three;lia) wk hi hj diff)).
  split;[reflexivity|]. split;apply (proj1 (vote_law _ _ _ _));reflexivity. Qed.
Theorem claim_7 : Trap 5 17 menu7 (input7 0) (script7 0).
Proof. split;[|exact fail_7_all]. intros u hu. unfold ltN in hu.
  destruct u as [|u];[exact pass_7_0|].
  destruct u as [|u];[exact pass_7_1|].
  destruct u as [|u];[exact pass_7_2|].
  destruct u as [|u];[exact pass_7_3|].
  destruct u as [|u];[exact pass_7_4|].
  destruct u as [|u];[exact pass_7_5|].
  destruct u as [|u];[exact pass_7_6|].
  destruct u as [|u];[exact pass_7_7|].
  destruct u as [|u];[exact pass_7_8|].
  destruct u as [|u];[exact pass_7_9|].
  destruct u as [|u];[exact pass_7_10|].
  destruct u as [|u];[exact pass_7_11|].
  destruct u as [|u];[exact pass_7_12|].
  destruct u as [|u];[exact pass_7_13|].
  destruct u as [|u];[exact pass_7_14|].
  destruct u as [|u];[exact pass_7_15|].
  destruct u as [|u];[exact pass_7_16|].
  lia. Qed.
