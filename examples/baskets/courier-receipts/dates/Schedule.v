From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar.

(* Connected. Prove every color equals the root using only the returned tree. *)
Definition a0 (k : nat) : nat := nth k [0;0;1] 0.
Definition b0 (k : nat) : nat := nth k [1;2;2] 0.
Theorem scheduleReceipt (n : nat) (hn : 3<=n) : Enough n 3 3 a0 b0.
Proof.
  assert (fit : FitsDates 3 3 a0 b0).
  { intros k hk. unfold ltN in hk.
  do 3 (destruct k as [|k];[split;apply Nat.ltb_lt;reflexivity|]).
  lia.
  }
  apply (escalate_law n 3 3 a0 b0 hn ltac:(unfold leN,two;lia) fit).
  intros q quiet. assert (root : forall k,k<3 -> q 0=q k).
  { assert (h0 : q 0=q 0) by reflexivity.
  assert (h1 : q 0=q 1) by exact (eq_trans h0 (quiet 0 ltac:(unfold ltN;lia))).
  assert (h2 : q 0=q 2) by exact (eq_trans h0 (quiet 1 ltac:(unfold ltN;lia))).
  intros k hk.
  destruct k as [|k];[exact h0|].
  destruct k as [|k];[exact h1|].
  destruct k as [|k];[exact h2|].
  lia.
  }
  intros x y hx hy. exact (eq_trans (eq_sym (root _ hx)) (root _ hy)).
Qed.
