From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar.

(* Connected. Prove every color equals the root using only the returned tree. *)
Definition a0 (k : nat) : nat := nth k [0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0] 0.
Definition b0 (k : nat) : nat := nth k [1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] 0.
Example receipt_0 (n : nat) (hn : 3<=n) : Enough n 17 16 a0 b0.
Proof.
  assert (fit : FitsDates 17 16 a0 b0).
  { intros k hk. unfold ltN in hk.
  do 16 (destruct k as [|k];[split;apply Nat.ltb_lt;reflexivity|]).
  lia.
  }
  apply (escalate_law n 17 16 a0 b0 hn ltac:(unfold leN,two;lia) fit).
  intros q quiet. assert (root : forall k,k<17 -> q 0=q k).
  { assert (h0 : q 0=q 0) by reflexivity.
  assert (h1 : q 0=q 1) by exact (eq_trans h0 (quiet 0 ltac:(unfold ltN;lia))).
  assert (h2 : q 0=q 2) by exact (eq_trans h0 (quiet 1 ltac:(unfold ltN;lia))).
  assert (h3 : q 0=q 3) by exact (eq_trans h0 (quiet 2 ltac:(unfold ltN;lia))).
  assert (h4 : q 0=q 4) by exact (eq_trans h0 (quiet 3 ltac:(unfold ltN;lia))).
  assert (h5 : q 0=q 5) by exact (eq_trans h0 (quiet 4 ltac:(unfold ltN;lia))).
  assert (h6 : q 0=q 6) by exact (eq_trans h0 (quiet 5 ltac:(unfold ltN;lia))).
  assert (h7 : q 0=q 7) by exact (eq_trans h0 (quiet 6 ltac:(unfold ltN;lia))).
  assert (h8 : q 0=q 8) by exact (eq_trans h0 (quiet 7 ltac:(unfold ltN;lia))).
  assert (h9 : q 0=q 9) by exact (eq_trans h0 (quiet 8 ltac:(unfold ltN;lia))).
  assert (h10 : q 0=q 10) by exact (eq_trans h0 (quiet 9 ltac:(unfold ltN;lia))).
  assert (h11 : q 0=q 11) by exact (eq_trans h0 (quiet 10 ltac:(unfold ltN;lia))).
  assert (h12 : q 0=q 12) by exact (eq_trans h0 (quiet 11 ltac:(unfold ltN;lia))).
  assert (h13 : q 0=q 13) by exact (eq_trans h0 (quiet 12 ltac:(unfold ltN;lia))).
  assert (h14 : q 0=q 14) by exact (eq_trans h0 (quiet 13 ltac:(unfold ltN;lia))).
  assert (h15 : q 0=q 15) by exact (eq_trans h0 (quiet 14 ltac:(unfold ltN;lia))).
  assert (h16 : q 0=q 16) by exact (eq_trans h0 (quiet 15 ltac:(unfold ltN;lia))).
  intros k hk.
  destruct k as [|k];[exact h0|].
  destruct k as [|k];[exact h1|].
  destruct k as [|k];[exact h2|].
  destruct k as [|k];[exact h3|].
  destruct k as [|k];[exact h4|].
  destruct k as [|k];[exact h5|].
  destruct k as [|k];[exact h6|].
  destruct k as [|k];[exact h7|].
  destruct k as [|k];[exact h8|].
  destruct k as [|k];[exact h9|].
  destruct k as [|k];[exact h10|].
  destruct k as [|k];[exact h11|].
  destruct k as [|k];[exact h12|].
  destruct k as [|k];[exact h13|].
  destruct k as [|k];[exact h14|].
  destruct k as [|k];[exact h15|].
  destruct k as [|k];[exact h16|].
  lia.
  }
  intros x y hx hy. exact (eq_trans (eq_sym (root _ hx)) (root _ hy)).
Qed.

(* Split. Admit this turn word and its complement at every input. *)
Definition a1 (k : nat) : nat := nth k [0;0;0;0;0;0;0;1;1;1;1;1;1;2;2;2;2;2;3;3;3;3;4;4;4;5;5;6;8;8;8;8;8;8;8;8;9;9;9;9;9;9;9;10;10;10;10;10;10;11;11;11;11;11;12;12;12;12;13;13;13;14;14;15] 0.
Definition b1 (k : nat) : nat := nth k [1;2;3;4;5;6;7;2;3;4;5;6;7;3;4;5;6;7;4;5;6;7;5;6;7;6;7;7;9;10;11;12;13;14;15;16;10;11;12;13;14;15;16;11;12;13;14;15;16;12;13;14;15;16;13;14;15;16;14;15;16;15;16;16] 0.
Definition word1 (k : nat) : bool := nth k [false;false;false;false;false;false;false;false;true;true;true;true;true;true;true;true;true] false.
Example receipt_1 (n : nat) (hn : 3<=n) : both (Checked n 17 64 a1 b1 (Phases word1)) (deny (Protected n 17 allOn (Phases word1))).
Proof.
  assert (fit : FitsDates 17 64 a1 b1).
  { intros k hk. unfold ltN in hk.
  do 64 (destruct k as [|k];[split;apply Nat.ltb_lt;reflexivity|]).
  lia.
  }
  assert (same : Quiet 64 a1 b1 word1).
  { intros k hk. unfold ltN in hk.
  do 64 (destruct k as [|k];[reflexivity|]).
  lia.
  }
  apply (witness_law n 17 64 a1 b1 word1 hn fit same).
  exists 0,8. unfold both,ltN,deny,eqB. split;[lia|]. split;[lia|].
  change (false<>true). discriminate.
Qed.
