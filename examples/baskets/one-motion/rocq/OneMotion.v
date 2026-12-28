From Stdlib Require Import ZArith Reals Lra Lia.
Require Import Lattice CommonCell SamePoint MotionArc Glide Walls.
Open Scope R_scope.
Local Abbreviation K := R.



Definition Trace (f g:K->K) :=
  continuity f /\ continuity g /\ Rising 0 1 f /\ Rising 0 1 g /\
  forall t:K, 0<=t -> t<=1 -> MatchAt t (f t) (g t).

Theorem start_law : posX 0 < wall 1689000000%Z /\ wall 1689000000%Z < posX 1.
Proof. unfold posX,numerX,denom,wall. split;lra. Qed.

Theorem trace_law : exists f g:K->K, Trace f g.
Proof.
  destruct (point_law 0 (Rle_refl _) Rle_0_1) as [x [y p]].
  destruct (point_law 1 Rle_0_1 (Rle_refl _)) as [u [v q]].
  assert (left:x<wall 1689000000%Z).
  { pose proof (proj2 (proj1 (proj2 p) 1689000000%Z)).
    pose proof (proj1 start_law). lra. }
  assert (right:wall 1689000000%Z<u).
  { pose proof (proj1 (proj1 (proj2 q) 1689000000%Z)).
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
  destruct (travel_law n 0 1 _ _ _ _ _ _ _ _ (Rle_refl _) Rlt_0_1 (Rle_refl _) p q
      (Rlt_trans _ _ _ left right) xl xh yl yh (ltac:(lia))) as [f [ct [_ [_ [inc m]]]]].
  exists f,(fun t=>height (f t)). split. exact ct.
  split. exact (continuity_comp _ _ ct (proj2 (proj2 continuous_law))).
  split. exact inc. split.
  - intros a b ha ab hb.
    apply (proj1 (increasing_law (proj1 (m a ha (ltac:(lra)))) (proj1 (m b (ltac:(lra)) hb)))).
    apply inc;assumption.
  - exact m.
Qed.

Theorem cut_law (x y:K) (same:Same x y) (i:Z) : x=wall i <-> y=wall i.
Proof. destruct (same i). split;lra. Qed.

Theorem distance_law (x y:K) (same:Same x y) : Rabs (x-y)<1/2000000.
Proof.
  destruct (span_law x) as [l [h [[a b]|[e [p q]]]]].
  - pose proof (proj1 (cut_law _ _ same l) b) as u. rewrite b,u,Rminus_diag,Rabs_R0;lra.
  - assert (f:wall l<y) by (pose proof (proj1 (same l));lra).
    assert (g:y<wall h) by (pose proof (proj2 (same h));lra).
    assert (w:wall h-wall l=1/2000000) by (rewrite e;unfold wall;rewrite plus_IZR;lra).
    destruct (Rle_dec 0 (x-y)). rewrite Rabs_right;lra. rewrite Rabs_left;lra.
Qed.

Definition Records (f g:K->K) :=
  forall t:K,0<=t -> t<=1 ->
    CommonCell.eval rival (f t) (g t)=0 /\ SameReadings (posX t) (f t) /\ SameReadings (posY t) (g t) /\
    (forall i:Z, (posX t=wall i <-> f t=wall i) /\ (posY t=wall i <-> g t=wall i)) /\
    Rabs (posX t-f t)<1/2000000 /\ Rabs (posY t-g t)<1/2000000.

Theorem records_law (f g:K->K) (h:Trace f g) : Records f g.
Proof.
  destruct h as [_ [_ [_ [_ m]]]]. intros t a b.
  destruct (m t a b) as [on0 [x y]].
  split. exact (proj2 on0).
  split. exact (reading_law _ _ (compares_law _ _ x)).
  split. exact (reading_law _ _ (compares_law _ _ y)).
  split. intro i. exact (conj (cut_law _ _ x i) (cut_law _ _ y i)).
  exact (conj (distance_law _ _ x) (distance_law _ _ y)).
Qed.

Theorem continuous_rival_law :
    (0 < disc original)%Z /\ det original<>0%Z /\ (disc rival < 0)%Z /\ det rival<>0%Z /\
    exists f g:K->K, Trace f g /\ Records f g.
Proof.
  destruct trace_law as [f [g h]].
  destruct shapes_law as [a [b [c d]]]. split. exact a. split. exact c. split. exact b. split. exact d.
  exists f,g. exact (conj h (records_law f g h)).
Qed.
