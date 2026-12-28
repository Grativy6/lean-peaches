From Stdlib Require Import ZArith Lia.
Require Import Lattice Fence GridOrder.
Open Scope Z_scope.



Definition scale : Z := 2000000.

Theorem aligned_law (u v : Z) (row : -173241303<=v /\ v<= -172337451)
    (scope:onGrid scale u v) : aligned scale u v.
Proof.
  unfold scale in *.
  destruct (Z_le_dec v (-173132682)) as [b0|b0].
  { exact (tree_law 2000000 (-173241303) (-173132682) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range0 pass0_law). }
  destruct (Z_le_dec v (-173020950)) as [b1|b1].
  { exact (tree_law 2000000 (-173132681) (-173020950) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range1 pass1_law). }
  destruct (Z_le_dec v (-172911302)) as [b2|b2].
  { exact (tree_law 2000000 (-173020949) (-172911302) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range2 pass2_law). }
  destruct (Z_le_dec v (-172782581)) as [b3|b3].
  { exact (tree_law 2000000 (-172911301) (-172782581) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range3 pass3_law). }
  destruct (Z_le_dec v (-172675284)) as [b4|b4].
  { exact (tree_law 2000000 (-172782580) (-172675284) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range4 pass4_law). }
  destruct (Z_le_dec v (-172559204)) as [b5|b5].
  { exact (tree_law 2000000 (-172675283) (-172559204) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range5 pass5_law). }
  destruct (Z_le_dec v (-172447150)) as [b6|b6].
  { exact (tree_law 2000000 (-172559203) (-172447150) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range6 pass6_law). }
  exact (tree_law 2000000 (-172447149) (-172337451) u v (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) scope range7 pass7_law).
Qed.
