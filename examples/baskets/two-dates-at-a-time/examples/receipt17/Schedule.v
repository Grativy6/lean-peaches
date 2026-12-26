From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar.

(* Split. Admit this turn word and its complement at every input. *)
Definition a0 (k : nat) : nat := nth k [0;0;0;0;0;0;0;1;1;1;1;1;1;2;2;2;2;2;3;3;3;3;4;4;4;5;5;6;8;8;8;8;8;8;8;8;9;9;9;9;9;9;9;10;10;10;10;10;10;11;11;11;11;11;12;12;12;12;13;13;13;14;14;15] 0.
Definition b0 (k : nat) : nat := nth k [1;2;3;4;5;6;7;2;3;4;5;6;7;3;4;5;6;7;4;5;6;7;5;6;7;6;7;7;9;10;11;12;13;14;15;16;10;11;12;13;14;15;16;11;12;13;14;15;16;12;13;14;15;16;13;14;15;16;14;15;16;15;16;16] 0.
Definition word0 (k : nat) : bool := nth k [false;false;false;false;false;false;false;false;true;true;true;true;true;true;true;true;true] false.
Theorem scheduleReceipt (n : nat) (hn : 3<=n) : both (Checked n 17 64 a0 b0 (Phases word0)) (deny (Protected n 17 allOn (Phases word0))).
Proof.
  assert (fit : FitsDates 17 64 a0 b0).
  { intros k hk. unfold ltN in hk.
  do 64 (destruct k as [|k];[split;apply Nat.ltb_lt;reflexivity|]).
  lia.
  }
  assert (same : Quiet 64 a0 b0 word0).
  { intros k hk. unfold ltN in hk.
  do 64 (destruct k as [|k];[reflexivity|]).
  lia.
  }
  apply (witness_law n 17 64 a0 b0 word0 hn fit same).
  exists 0,8. unfold both,ltN,deny,eqB. split;[lia|]. split;[lia|].
  change (false<>true). discriminate.
Qed.
