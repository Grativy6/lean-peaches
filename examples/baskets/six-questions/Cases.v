From Stdlib Require Import Arith Bool List Lia.
Require Import Board.
Import ListNotations.

Definition jam g := blocked 2 g axis.

Theorem allCases : length (patterns 9 board) = 64 /\ forallb jam (patterns 9 board) = true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem covered g (ok : In g (patterns 9 board)) : blocked 2 g axis = true.
Proof.
  exact (proj1 (forallb_forall jam (patterns 9 board)) (proj2 allCases) g ok).
Qed.
