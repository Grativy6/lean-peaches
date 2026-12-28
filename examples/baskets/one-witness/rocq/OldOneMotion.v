From Stdlib Require Import ZArith Reals Lra Lia.
Require Import OldLens OldLattice OldCommonCell OldSamePoint OldMotionArc OldGlide OldWalls.
Open Scope R_scope.
Local Abbreviation K := R.



Definition Trace (view:Plan) (f g:K->K) :=
  continuity f /\ continuity g /\ Rising 0 1 f /\ Rising 0 1 g /\
  forall t:K, 0<=t -> t<=1 -> MatchAt view t (f t) (g t).

Theorem start_law : posX 0 < wall 1689000000%Z /\ wall 1689000000%Z < posX 1.
Proof. unfold posX,numerX,denom,wall. split;lra. Qed.

Theorem trace_law {view:Plan} (safe:Clean view) : exists f g:K->K, Trace view f g.
Proof.
  destruct (point_law safe 0 (Rle_refl _) Rle_0_1) as [x [y p]].
  destruct (point_law safe 1 Rle_0_1 (Rle_refl _)) as [u [v q]].
  assert (left:x<wall 1689000000%Z).
  { pose proof (proj2 (proj1 (proj2 p) 1689000000%Z (clear_law view _ (or_introl eq_refl)))).
    pose proof (proj1 start_law). lra. }
  assert (right:wall 1689000000%Z<u).
  { pose proof (proj1 (proj1 (proj2 q) 1689000000%Z (clear_law view _ (or_introl eq_refl)))).
    pose proof (proj2 start_law). lra. }
  destruct (interior_law 0 (Rle_refl _) Rle_0_1) as [l [_ [k _]]].
  destruct (interior_law 1 Rle_0_1 (Rle_refl _)) as [_ [h [_ j]]].
  assert (xl:wall 1688000000%Z <= posX 0) by (unfold wall;lra).
  assert (xh:posX 1 <= wall 1692000000%Z) by (unfold wall;lra).
  assert (yl:wall (-174000000)%Z <= posY 0) by (unfold wall;lra).
  assert (yh:posY 1 <= wall (-172000000)%Z) by (unfold wall;lra).
  assert (step:exists n:nat,(6000000<Z.of_nat n)%Z).
  { exists (Z.to_nat 6000001). rewrite Z2Nat.id;lia. }
  destruct step as [n size].
  destruct (travel_law safe n 0 1 _ _ _ _ _ _ _ _ (Rle_refl _) Rlt_0_1 (Rle_refl _) p q
      (Rlt_trans _ _ _ left right) xl xh yl yh (ltac:(lia))) as [f [ct [_ [_ [inc m]]]]].
  exists f,(fun t=>height (f t)). split. exact ct.
  split. exact (continuity_comp _ _ ct (proj2 (proj2 continuous_law))).
  split. exact inc. split.
  - intros a b ha ab hb.
    apply (proj1 (increasing_law (proj1 (m a ha (ltac:(lra)))) (proj1 (m b (ltac:(lra)) hb)))).
    apply inc;assumption.
  - exact m.
Qed.

Theorem distance_law {view:Plan} (x y:K) (same:Same view x y) : Rabs (x-y)<2/2000000.
Proof.
  destruct (span_law view x) as [l [h [pl [ph s]]]].
  destruct s as [[_ b]|[_ [step [p [q _]]]]].
  - destruct (same l pl). unfold Rabs;destruct Rcase_abs;lra.
  - pose proof (proj1 (same l pl)). pose proof (proj2 (same h ph)).
    pose proof (step_law _ _ step). unfold Rabs;destruct Rcase_abs;lra.
Qed.
