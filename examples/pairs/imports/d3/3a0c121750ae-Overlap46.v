From Stdlib Require Import ZArith Lia.
Require Import Fare46.
Open Scope Z_scope.

Definition works (v:Z) := exists t,feasible 3804 16982 v t.

Lemma criteria v t :
  feasible 3804 16982 v t <->
  2<=t /\ 3133520*t+v+54<=fee 3804 v /\ v+54<=96445*t.
Proof.
  unfold feasible,amount. change (fee 3804 16982) with 645996. lia.
Qed.

Theorem gap v (low:645993<=v) : works v <-> v<=675061 \/ 676788<=v.
Proof.
  pose proof (round 3804 v) as cost.
  split.
  - intros [t ok]. apply criteria in ok. lia.
  - intros [small|high].
    + exists 7. apply criteria. lia.
    + set (t:=(v+54+96444)/96445). exists t. apply criteria.
      pose proof (Z.div_mod (v+54+96444) 96445 ltac:(lia)) as d.
      pose proof (Z.mod_pos_bound (v+54+96444) 96445 ltac:(lia)) as e.
      fold t in d. destruct (Z_le_gt_dec t 8);lia.
Qed.
