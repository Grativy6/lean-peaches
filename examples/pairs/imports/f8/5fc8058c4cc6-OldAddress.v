(* The only inputs for the address are an existing ending of the row
   number, its size, and the finite reading at that ending. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia List.
Require Import BothSides RowTapes.
Require RowScale OddArithmetic.
Import ListNotations.

Open Scope nat_scope.
Definition hit := RowScale.hit.
Definition warning n k :=
  Nat.log2_up (RowScale.ways n k + if k <? n then 1 else 0)=S (Nat.log2_up (RowScale.ways n k)).

(* Reuse the width test in Room A's SevenLamps, with the same Pascal sum. *)
Lemma width_edge m (pos:0<m) :
    Nat.log2_up (S m)=S (Nat.log2_up m) <-> exists b,m=2^b.
Proof.
  split.
  - intro extra. exists (Nat.log2_up m).
    destruct (Nat.eq_dec m 1) as [same|ne];[subst;reflexivity|].
    pose proof (Nat.log2_up_spec m ltac:(lia)).
    assert (hi:~S m<=2^Nat.log2_up m).
    { intro h. apply (proj1 (Nat.log2_up_le_pow2 (S m) _ ltac:(lia))) in h. lia. }
    lia.
  - intros [b eq]. subst. rewrite Nat.log2_up_succ_pow2,Nat.log2_up_pow2;lia.
Qed.

Theorem power_rule n k : warning n k <-> hit n k.
Proof.
  unfold warning,hit,RowScale.hit,OddArithmetic.power.
  pose proof (RowScale.larger n 0 k (Nat.le_0_l _)) as lo.
  change (1<=RowScale.ways n k) in lo.
  destruct (Nat.ltb_spec k n).
  - rewrite Nat.add_1_r,width_edge by lia. tauto.
  - rewrite Nat.add_0_r. split;[lia|intros [h _];lia].
Qed.

Definition later n := warning n 16 /\ n<>33.

Open Scope Z_scope.

Fixpoint slope x y cs :=
  match cs with
  | []=>0
  | _::xs=>eval y xs+x*slope x y xs
  end.

Lemma divided x y cs : eval x cs-eval y cs=(x-y)*slope x y cs.
Proof.
  induction cs as [|c cs ih];[cbn [eval slope];ring|].
  cbn [eval slope].
  replace (eval x cs) with ((x-y)*slope x y cs+eval y cs) by lia. ring.
Qed.

Definition word m := (2^64*value m-1) mod 2^8285.

Definition addresses := forall n, later n ->
  exists m:Z, 2^105<=m /\ m<2^8209 /\ (2^8209|Z.of_nat n-m) /\ In (word m) rows.

Lemma above_mod a b m (r:0<=b<m) (pos:0<=a) (same:(m|a-b)) : b<=a.
Proof.
  destruct same as [u hu]. destruct (Z_le_gt_dec 0 u) as [ok|bad];[nia|].
  assert (u*m<= -1*m) by (apply Z.mul_le_mono_nonneg_r;lia). nia.
Qed.

Lemma mod_same a b m (pos:0<m) (same:(m|a-b)) : a mod m=b mod m.
Proof.
  destruct same as [u hu]. replace a with (b+u*m) by lia.
  rewrite Z.mod_add by lia;reflexivity.
Qed.
