From Stdlib Require Import ZArith.
Require Import TwoTargets.
Local Open Scope Z_scope.
Theorem no8191 : absent 589753 339805 287908=true. Proof. vm_compute;reflexivity. Qed.
