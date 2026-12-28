From Stdlib Require Import ZArith Reals Lra Lia.
Require Import OldLattice OldFineGrid OldLens OldCommonCell OldSamePoint OldMotionArc OldGlide OldWalls OldOneMotion.
Open Scope R_scope.
Local Abbreviation K := R.

Definition OldReports (view:Plan) (x u:K) :=
  forall i:Z, view i=true -> (x<=wall i <-> u<=wall i) /\ (wall i<=x <-> wall i<=u).
Definition Answers (view:Plan) (r x y:K) :=
  eval rival x y=0 /\ OldReports view (posX r) x /\ OldReports view (posY r) y.
Definition PerTime (view:Plan) := forall r:K, 0<=r -> r<=1 -> exists x y:K, Answers view r x y.
Definition OneTrip (view:Plan) :=
  exists f g:K->K, continuity f /\ continuity g /\ Rising 0 1 f /\ Rising 0 1 g /\
    forall r:K, 0<=r -> r<=1 -> Answers view r (f r) (g r).

Theorem crossing_time (i:Z) (lo:(1688076732<i)%Z) (hi:(i<=1690286444)%Z):
    exists t:K, 0<t /\ t<1 /\ posX t=wall i.
Proof.
  assert (a:posX 0<wall 1688076733%Z) by (unfold wall,posX,numerX,denom;lra).
  assert (b:wall 1690286444%Z<posX 1) by (unfold wall,posX,numerX,denom;lra).
  pose proof (wall_law 1688076733%Z i (ltac:(lia))).
  pose proof (wall_law i 1690286444%Z hi).
  exact (meeting_law 0 1 (wall i) posX trueX (proj1 continuous_law)
    (fun t s w => proj1 (source_law t s w)) (Rle_refl _) Rlt_0_1 (Rle_refl _) (ltac:(lra)) (ltac:(lra))).
Qed.

Theorem breaks_law (view:Plan) (i j:Z) (bad:Conflict i j)
    (vi:view i=true) (vj:view j=true):
    exists r:K, 0<r /\ r<1 /\ posX r=wall i /\ wall j<posY r /\
      forall x y, ~ Answers view r x y.
Proof.
  destruct (switch_law i j bad) as [pos [neg [ix [iy [jx jy]]]]].
  destruct (crossing_time i ix iy) as [r [lo [hi eq]]].
  apply IZR_lt in pos,neg. rewrite vertex_law in pos,neg.
  assert (hp:0 < eval original (wall i) (wall j)) by lra.
  assert (en:eval rival (wall i) (wall j) < 0) by lra.
  assert (wi:World (wall i) (wall j)).
  { unfold wall. apply IZR_lt in ix,jx. apply IZR_le in iy,jy. repeat split;lra. }
  assert (above:wall j<posY r).
  { destruct (Rle_dec (posY r) (wall j)) as [h|h];[|lra].
    destruct (interior_law r (ltac:(lra)) (ltac:(lra))) as [a [b [c d]]].
    assert (inside:World (posX r) (posY r)) by (repeat split;lra).
    pose proof (ordered_law _ _ _ _ wi inside (ltac:(lra)) h).
    pose proof (parent_law r (ltac:(lra)) (ltac:(lra))). lra. }
  exists r. split;[exact lo|]. split;[exact hi|]. split;[exact eq|]. split;[exact above|].
  intros x y [hit [xc yc]].
  specialize (xc i vi). specialize (yc j vj).
  assert (x=wall i) by lra. subst x.
  assert (up:wall j<=y) by lra.
  assert (slope:ySlope (wall i) (wall j) y<0).
  { destruct wi as [l [h [k g]]]. unfold ySlope,rival. cbn [bb cc ee conic fst snd]. lra. }
  pose proof (difference_law (wall i) (wall j) (wall i) y) as ds.
  replace (wall i-wall i) with 0 in ds by ring. nra.
Qed.

Theorem clean_law {view:Plan} (p:PerTime view) : Clean view.
Proof.
  intros i j bad a b.
  destruct (breaks_law view i j bad a b) as [r [lo [hi [_ [_ z]]]]].
  destruct (p r (ltac:(lra)) (ltac:(lra))) as [x [y h]]. exact (z x y h).
Qed.

Theorem time_law {view:Plan} (p:OneTrip view) : PerTime view.
Proof.
  destruct p as [f [g [_ [_ [_ [_ h]]]]]]. intros t a b. exists (f t),(g t). exact (h t a b).
Qed.

Theorem motion_law {view:Plan} (h:Clean view) : OneTrip view.
Proof.
  destruct (trace_law h) as [f [g [c [d [hf [hg w]]]]]].
  exists f,g. split;[exact c|]. split;[exact d|]. split;[exact hf|]. split;[exact hg|].
  intros t a b. destruct (w t a b) as [z [x y]].
  split. exact (proj2 z). split;intros i k;[apply x|apply y];left;assumption.
Qed.

Theorem trip_iff (view:Plan) : OneTrip view <-> Clean view.
Proof. split. intro h. exact (clean_law (time_law h)). exact motion_law. Qed.

Theorem lift_iff (view:Plan) : PerTime view <-> OneTrip view.
Proof. split. intro h. exact (motion_law (clean_law h)). exact time_law. Qed.
