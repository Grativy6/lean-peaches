From Stdlib Require Import ZArith Lia.
Require Import PairStrips PairLedger PairVertex.
Open Scope Z_scope.




Definition Digit (k : Z) := k=1 \/ k=10 \/ k=100 \/ k=1000 \/ k=10000 \/ k=100000 \/ k=1000000.

Theorem place_law (n:nat) (bound:(n<=6)%nat) : Digit (10^Z.of_nat n).
Proof.
  unfold Digit.
  do 7 (destruct n as [|n]; [vm_compute;tauto|]). lia.
Qed.

Theorem aligned_law (k u v:Z) (digit:Digit k) (row:rows k v)
    (scope:onGrid k u v) : aligned k u v.
Proof.
  unfold rows in row. destruct digit as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]].
  - exact (tree_law 1 (-89) (-86) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range0 pass0_law).
  - exact (tree_law 10 (-868) (-862) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range1 pass1_law).
  - exact (tree_law 100 (-8664) (-8617) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range2 pass2_law).
  - exact (tree_law 1000 (-86623) (-86169) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range3 pass3_law).
  - exact (tree_law 10000 (-866209) (-861687) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range4 pass4_law).
  - exact (tree_law 100000 (-8662067) (-8616873) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range5 pass5_law).
  - exact (tree_law 1000000 (-86620653) (-86168726) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range6 pass6_law).
Qed.
