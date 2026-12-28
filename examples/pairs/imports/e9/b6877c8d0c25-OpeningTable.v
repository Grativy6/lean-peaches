From Stdlib Require Import ZArith Bool.
Require Import FourColumns.
Open Scope Z_scope.
Lemma record : (
  read4 59 0 0 1 && read4 59 1 3 0 &&
  read4 187 0 1 0 && read4 187 1 2 1 &&
  read4 315 0 2 1 && read4 315 1 1 0 &&
  read4 443 0 3 0 && read4 443 1 0 1 &&
  read4 78 0 0 0 && read4 78 1 1 1 &&
  read4 206 0 3 1 && read4 206 1 2 0 &&
  read4 334 0 2 0 && read4 334 1 3 1 &&
  read4 462 0 1 1 && read4 462 1 0 0)%bool=true.
Proof. vm_compute;reflexivity. Qed.
