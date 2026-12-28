(* Check all nine real factors. No approximation to a complex root
   is used as a proof input. *)
From Stdlib Require Import List Arith Lia.
Require Import TraceData QuadraticFrame QuadraticTest.

Theorem four_points : profile four 2.
Proof.
  change 2 with (length starts4).
  apply (certify four equation4 den4 num4 starts4).
  - cbn;lia.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.

Theorem six_points : profile six 3.
Proof.
  change 3 with (length starts6).
  apply (certify six equation6 den6 num6 starts6).
  - cbn;lia.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.

Theorem eight_points : profile eight 4.
Proof.
  change 4 with (length starts8).
  apply (certify eight equation8 den8 num8 starts8).
  - cbn;lia.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.
