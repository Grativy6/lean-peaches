From Stdlib Require Import ZArith List Lia.
Require Import Rounding TwoSigns TwoDigits Schedule.
Open Scope Z_scope.

Definition canPay x target budget :=
  exists D, Z.of_nat (length D)<=budget /\ fits D precision /\
    forall m,64<=m<=target -> mixed x m D.
Definition prior x :=
  reported x earlier /\
  Z.testbit x 8388604=true /\ Z.testbit x 8388605=true /\ Z.testbit x 8388606=true.

Lemma revised_ok x (bits:reported x revised) :
    fits (marks revised) precision /\
    forall m, 64<=m<=last -> mixed x m (marks revised).
Proof. exact (scheduled _ _ _ _ x (proj1 (proj2 checked_routes)) bits). Qed.

Theorem both_widths count x m y (given:loss_inputs count) (tested:correctAt x precision)
   (bits:reported x revised) (range:28<=m<=last) (mirror_y:mirror m y) : full count m y.
Proof.
  destruct (revised_ok _ bits) as [fit prices].
  exact (full_mixed m x precision (marks revised) count y given (proj1 range) mirror_y
    ltac:(unfold precision;lia) tested fit ltac:(intro;apply prices;lia)).
Qed.

Theorem exact_price x target budget (bits:reported x revised) (past:original<=target) :
    canPay x target budget <-> 64<=budget /\ target<=last.
Proof.
  destruct (revised_ok _ bits) as [fit mixed].
  split.
  - intros [D [size [depth all]]].
    pose proof (minimum x D ltac:(intros; apply all;lia)) as lim.
    assert (low:64<=original) by (unfold original;lia).
    pose proof (ceiling x precision target (ex_intro _ D
      (conj depth (all target ltac:(lia))))) as room.
    assert (high:target<=last).
    { destruct (Z_le_gt_dec target last);[assumption|].
      pose proof (low_moves (last+1) target ltac:(lia)).
      change (8388610<=bandLo target) in H. unfold precision in room. lia. }
    lia.
  - intros [cost cap]. exists (marks revised). split.
    + rewrite count_marks, (proj2 (proj2 (proj2 (proj2 checked_routes))));lia.
    + split;[assumption|]. intros;apply mixed;lia.
Qed.

Theorem former x m (bits:prior x) (late:64<=m) :
    admits x oldDepth m <-> m<=middle.
Proof.
  destruct bits as [ok [b0 [b1 b2]]]. split.
  - intros [D [fit digits]].
    destruct (Z_le_gt_dec m middle);[assumption|].
    pose proof (low_moves (middle+1) m ltac:(lia)) as bottom.
    change (8388604<=bandLo m) in bottom.
    destruct (digits false) as [j [mem [[lo hi] zero]]].
    specialize (fit j mem). unfold oldDepth in fit.
    assert (j=8388604 \/ j=8388605 \/ j=8388606) by lia.
    destruct H as [eq|[eq|eq]]; rewrite eq in zero;congruence.
  - intro top. destruct (scheduled _ _ _ _ x (proj1 checked_routes) ok) as [fit mixed].
    exists (marks earlier). split;[assumption|apply mixed;lia].
Qed.

Theorem last_possible x m (bits:reported x revised)
    (depth:correctAt x precision /\ ~correctAt x (precision+1)) (late:64<=m) :
    (exists d, 0<=d /\ correctAt x d /\ admits x d m) <-> m<=last.
Proof.
  split.
  - intros [d [_ [ok good]]].
    assert (d<=precision).
    { destruct (Z_le_gt_dec d precision);[assumption|]. exfalso;apply (proj2 depth).
      eapply Z.divide_trans;[|exact ok]. apply before;unfold precision in *;lia. }
    pose proof (ceiling x d m good) as room.
    destruct (Z_le_gt_dec m last);[assumption|].
    pose proof (low_moves (last+1) m ltac:(lia)) as bottom.
    change (8388610<=bandLo m) in bottom. unfold precision in *. lia.
  - intro low. exists precision. split;[unfold precision;lia|].
    split; [exact (proj1 depth)|].
    destruct (revised_ok x bits) as [fit works].
    exists (marks revised). split;[assumption|apply works;lia].
Qed.
