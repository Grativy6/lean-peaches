(* The first eight allowances. Check each child by a small prefix,
   then count all distinct words at every deeper precision. *)
From Stdlib Require Import Arith ZArith Lia List.
Require Import PolynomialRows MixedTail WordLifts BranchModel ExactLists OneRegion ForkCases ForkRead.
Import ListNotations.
Open Scope Z_scope.

Definition address (j:nat) := A + bits 47*Z.of_nat j.
Definition hub t := stop 98 143 true 50 (address t).
Definition side t (moving:bool) :=
  stop 98 (if moving then 144 else 143) moving 50 (address t).
Definition west t := side t (Nat.even t).
Definition east t := side t (negb (Nat.even t)).
Definition proof_at t :=
   let n:=row (Z.of_nat t) in
   pass n A 47 (hub t) &&
   pass n A 48 (west t) && pass n R 48 (east t) &&
   (bill n A 48 (west t) =? Z.of_nat (codeL t)) &&
   (bill n R 48 (east t) =? Z.of_nat (codeR t)).

Lemma eight : forallb proof_at (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma data t : (t<8)%nat ->
   pass (Z.of_nat (input t)) A 47 (hub t)=true /\
   pass (Z.of_nat (input t)) A 48 (west t)=true /\
   pass (Z.of_nat (input t)) R 48 (east t)=true /\
   bill (Z.of_nat (input t)) A 48 (west t)=Z.of_nat (codeL t) /\
   bill (Z.of_nat (input t)) R 48 (east t)=Z.of_nat (codeR t).
Proof.
  intro T. pose proof eight as E. apply forallb_forall with (x:=t) in E;[|apply in_seq;lia].
  unfold proof_at in E. rewrite !Bool.andb_true_iff,!Z.eqb_eq in E. rewrite !input_ok. tauto.
Qed.

Definition exact k a d n := forall q, (50<=q)%nat ->
   counts (portion k a d q) (Z.of_nat n).
Theorem observed t : (t<8)%nat ->
  exact (input t) A 48 (codeL t) /\ exact (input t) R 48 (codeR t).
Proof.
  intro T. destruct (data _ T) as [_ [U [V [X Y]]]]. split;intros q Q.
  - rewrite <-X. apply beyond;[exact U|exact Q].
  - rewrite <-Y. apply beyond;[exact V|exact Q].
Qed.

Lemma address_ok j : (j<8)%nat ->
   address j mod bits 47=A /\ 0<=address j<bits 50.
Proof.
  intro J. unfold address. split.
  - rewrite Z.mul_comm,Z.mod_add,Z.mod_small by (unfold A;change (bits 47) with 140737488355328;lia).
    easy.
  - change (bits 47) with 140737488355328. change (bits 50) with 1125899906842624.
    unfold A;lia.
Qed.
Theorem positions t j : (t<8)%nat -> (j<8)%nat ->
  (seen (input t) 50 (address j) <-> j=t \/ (2*j<t)%nat).
Proof.
  intros T J. destruct (data _ T) as [D _].
  destruct (passes _ _ _ _ D) as [_ [_ [_ [_ [_ [_ C]]]]]].
  destruct (address_ok j J) as [E U]. destruct (C (address j) E U) as [r F].
  rewrite (which_word _ _ _ _ _ U F).
  unfold selected,later,hub;cbn [cutoff moving saved].
  rewrite Bool.orb_true_iff,!Bool.andb_true_iff,Z.eqb_eq,Z.ltb_lt,Z.leb_le,input_ok.
  unfold row,stride,address,A,B. change (bits 47) with 140737488355328. lia.
Qed.
