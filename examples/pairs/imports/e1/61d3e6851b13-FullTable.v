From Stdlib Require Import Arith.
Require Import GateList.

Lemma one : table 1=true. Proof. vm_compute;reflexivity. Qed.
Lemma two : table 2=true. Proof. vm_compute;reflexivity. Qed.
Lemma three : table 3=true. Proof. vm_compute;reflexivity. Qed.
Lemma firstAgain : table 32=true. Proof. vm_compute;reflexivity. Qed.
