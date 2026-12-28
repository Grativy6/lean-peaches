(* The selected fixed-pair theorem also includes a multiplier of 32.
   Match the exact earlier size hypothesis, retaining the smaller edge. *)
From Stdlib Require Import ZArith Arith Lia.
Require Import ResidueRow AllExponents IntegerShifts OneFactor NeighborData.
Require ShortPrice.
Local Open Scope Z_scope.

Definition edge := 55636937.
Definition far p := (16<p)%nat /\ cap 32+1<Z.of_nat p /\ sample edge<Z.of_nat p.

Lemma cancel_near p x (range: -p<x<p) (div:(p|x)) : x=0.
Proof.
  destruct (Z.lt_trichotomy x 0) as [a|[a|a]];[|exact a|].
  - pose proof (Z.divide_pos_le p (-x) ltac:(lia) (proj2 (Z.divide_opp_r _ _) div));lia.
  - pose proof (Z.divide_pos_le p x a div);lia.
Qed.

Lemma increasing x y (lo:0<=x) (lt:x<y) : sample x<sample y.
Proof.
  replace x with (Z.of_nat (Z.to_nat x)) by lia.
  replace y with (Z.of_nat (Z.to_nat y)) by lia.
  rewrite !sample_eq;unfold amount;apply Nat2Z.inj_lt.
  pose proof (ShortPrice.grows (S (Z.to_nat x)) (Z.to_nat y) 16 ltac:(lia)) as a.
  rewrite R.legal in a.
  pose proof (R.larger (Z.to_nat x) 0 15 ltac:(lia)).
  change (1<=R.ways (Z.to_nat x) 15)%nat in H;lia.
Qed.
Lemma nonneg x (lo:0<=x) : 0<=sample x.
Proof.
  replace x with (Z.of_nat (Z.to_nat x)) by lia.
  rewrite sample_eq;unfold amount;lia.
Qed.

Theorem force p s r c d (h:far p) (data:pair 32 p s r c d) : c=33 /\ d=34.
Proof.
  destruct h as [hi [h1 h2]].
  destruct data as [pc [pd [cl [du [cop [_ [_ [adj digit]]]]]]]].
  assert (value:cap 32=3095468828852400) by reflexivity.
  assert (limit:0<cap 32) by lia.
  assert (sub:(upperCap 32|cap 32)) by (exists 429;reflexivity).
  pose proof (Z.divide_trans _ _ _ du sub) as dl.
  pose proof (Z.divide_pos_le _ _ limit cl).
  pose proof (Z.divide_pos_le _ _ limit dl).
  assert (matchd:c+1=d) by (pose proof (cancel_near (Z.of_nat p) (c+1-d) ltac:(lia) adj);lia).
  assert (near:c<=edge).
  { pose proof (Z.divide_pos_le _ _ limit (join _ _ _ cop cl dl)).
    unfold edge;nia. }
  assert (b:sample c<=sample edge).
  { destruct (proj1 (Z.lt_eq_cases _ _) near) as [u|u];[pose proof (increasing c edge ltac:(lia) u);lia|now rewrite u]. }
  assert (at33:sample 33=two 32) by (vm_compute;reflexivity).
  assert (eq:sample c=sample 33).
  { pose proof (nonneg c ltac:(lia)).
    assert (pwr:two 32=4294967296) by reflexivity.
    replace (d-1) with c in digit by lia.
    pose proof (cancel_near (Z.of_nat p) (sample c-two 32) ltac:(lia) digit);lia. }
  destruct (Z.lt_trichotomy c 33) as [u|[u|u]];[pose proof (increasing c 33 ltac:(lia) u)|
    |pose proof (increasing 33 c ltac:(lia) u)];lia.
Qed.
