From Stdlib Require Import ZArith Reals Lra Lia.
Require Import OldLens OldLattice OldCommonCell OldSamePoint.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation embed := IZR.
Local Abbreviation abs := Rabs.

Definition positiveDen (t : K) :=
  (denom t + 1 + abs (denom t - 1))/2.

Definition trueX (t : K) :=
  numerX t / positiveDen t.

Definition trueY (t : K) :=
  numerY t / positiveDen t.

Definition aval (x : K) :=
  embed (bb rival)*x + embed (ee rival).

Definition bval (x : K) :=
  (embed (aa rival)*x+embed (dd rival))*x + embed (ff rival).

Definition rad (x : K) :=
  aval x * aval x - 4*embed (cc rival)*bval x.

Definition xSlope (x u y : K) :=
  embed (aa rival)*(x+u) + embed (bb rival)*y + embed (dd rival).

Definition ySlope (x y v : K) :=
  embed (bb rival)*x + embed (cc rival)*(y+v) + embed (ee rival).

Definition height (x:K) := (-aval x - sqrt (Rabs (rad x))) / (2*embed (cc rival)).

Definition On (x y:K) := World x y /\ OldCommonCell.eval rival x y=0.

Definition MatchAt (view:Plan) (r x y:K) :=
  On x y /\ Same view (posX r) x /\ Same view (posY r) y.

Theorem source_law (r:K) (a:0<=r) (b:r<=1) : trueX r=posX r /\ trueY r=posY r.
Proof.
  assert (u:0<=denom r-1) by (unfold denom;nra).
  assert (eq:positiveDen r=denom r) by (unfold positiveDen;rewrite Rabs_right;lra).
  unfold trueX,trueY,posX,posY. rewrite eq. auto.
Qed.

Theorem continuous_law : continuity trueX /\ continuity trueY /\ continuity height.
Proof.
  assert (p:forall t, positiveDen t<>0).
  { intro t. unfold positiveDen. pose proof (Rle_abs (-(denom t-1))). rewrite Rabs_Ropp in H. lra. }
  assert (cd:continuity positiveDen).
  { intro t. unfold positiveDen,denom,Rdiv. reg. }
  assert (cs:continuity (fun x => sqrt (Rabs (rad x)))).
  { intro x. apply (continuity_pt_comp (fun t => Rabs (rad t)) sqrt).
    - unfold rad,aval,bval. reg.
    - apply continuity_pt_sqrt. apply Rabs_pos. }
  repeat split; intro t.
  - unfold trueX. apply continuity_pt_div;[unfold numerX;reg|apply cd|apply p].
  - unfold trueY. apply continuity_pt_div;[unfold numerY;reg|apply cd|apply p].
  - unfold height,Rdiv. apply continuity_pt_mult.
    + apply continuity_pt_minus. unfold aval. reg. apply cs.
    + apply continuity_pt_const. red. reflexivity.
Qed.

Theorem progress_law (a b:K) (lo:0<=a) (ab:a<b) (hi:b<=1) :
    posX a<posX b /\ posY a<posY b.
Proof.
  pose proof (positive_law a lo (ltac:(lra))) as ia.
  pose proof (positive_law b (ltac:(lra)) hi) as ib.
  assert (p:0<=a*b) by nra.
  assert (dx:numerX b * denom a - numerX a * denom b =
      (b-a)*(1935867249439332575103360+1396028927281660825440*(b+a)+790347494397019608*b*a))
    by (unfold numerX,denom;ring).
  assert (dy:numerY b * denom a - numerY a * denom b =
      (b-a)*(792678767355602496974976-271371001489631836128*(b+a)+718412002115353224*b*a))
    by (unfold numerY,denom;ring).
  assert (x:numerX a*denom b < numerX b*denom a).
  { apply Rminus_gt. rewrite dx. apply Rmult_lt_0_compat;lra. }
  assert (y:numerY a*denom b < numerY b*denom a).
  { apply Rminus_gt. rewrite dy. apply Rmult_lt_0_compat;lra. }
  unfold posX,posY. split;apply (Rmult_lt_reg_r (denom a*denom b));try nra.
  - replace (numerX a/denom a*(denom a*denom b)) with (numerX a*denom b) by (field;lra).
    replace (numerX b/denom b*(denom a*denom b)) with (numerX b*denom a) by (field;lra). exact x.
  - replace (numerY a/denom a*(denom a*denom b)) with (numerY a*denom b) by (field;lra).
    replace (numerY b/denom b*(denom a*denom b)) with (numerY b*denom a) by (field;lra). exact y.
Qed.

Theorem point_law {view:Plan} (ok:Clean view) (r:K) (lo:0<=r) (hi:r<=1) : exists x y:K, MatchAt view r x y.
Proof.
  destruct (shared_law ok r lo hi) as [x [y [hit [s t]]]].
  destruct (interior_law r lo hi) as [a [b [c d]]].
  pose proof (proj1 (proj2 (s 1676000000%Z (ltac:(right; unfold Nail;lia))))) as x1.
  pose proof (proj1 (proj1 (s 1704000000%Z (ltac:(right; unfold Nail;lia))))) as x2.
  pose proof (proj1 (proj2 (t (-178000000)%Z (ltac:(right; unfold Nail;lia))))) as y1.
  pose proof (proj1 (proj1 (t (-168000000)%Z (ltac:(right; unfold Nail;lia))))) as y2.
  unfold wall in x1,x2,y1,y2.
  exists x,y. split. split. repeat split;lra. exact hit. exact (conj s t).
Qed.

Theorem slopes_law (x y u v:K) (p:World x y) (q:World u v) :
    0<xSlope x u v /\ ySlope x y v<0.
Proof.
  destruct p as [x0 [x1 [y0 y1]]]. destruct q as [u0 [u1 [v0 v1]]].
  unfold xSlope,ySlope,rival. cbn [aa bb cc dd ee conic fst snd]. split;lra.
Qed.

Theorem difference_law (x y u v:K) :
    OldCommonCell.eval rival u v - OldCommonCell.eval rival x y =
      (u-x)*xSlope x u v + (v-y)*ySlope x y v.
Proof. unfold OldCommonCell.eval,xSlope,ySlope. ring. Qed.

Theorem increasing_law {x y u v:K} (p:On x y) (q:On u v) : x<u <-> y<v.
Proof.
  destruct (slopes_law _ _ _ _ (proj1 p) (proj1 q)) as [a b].
  pose proof (difference_law x y u v) as e. rewrite (proj2 q),(proj2 p) in e.
  split;intro; nra.
Qed.

Theorem height_law (x y:K) (p:On x y) : height x=y.
Proof.
  pose proof (proj2 (slopes_law _ _ _ _ (proj1 p) (proj1 p))) as h.
  pose proof (proj2 p) as eq.
  set (c:=embed (cc rival)).
  assert (neg:2*c*y+aval x<0) by (unfold aval,c;unfold ySlope in h;lra).
  assert (ne:2*c<>0) by (unfold c,rival;cbn [cc conic fst snd];lra).
  assert (z:c*y*y+aval x*y+bval x=0) by
    (unfold c,aval,bval;unfold OldCommonCell.eval in eq;lra).
  assert (k:rad x=Rsqr (-(2*c*y+aval x))).
  { unfold rad,Rsqr. fold c. replace (bval x) with (-(c*y*y+aval x*y)) by lra. ring. }
  unfold height. rewrite k,Rabs_right by (pose proof (Rle_0_sqr (-(2*c*y+aval x)));lra).
  rewrite sqrt_Rsqr_abs,Rabs_right by lra. fold c. field;lra.
Qed.

Theorem between_law (x y u v z:K) (p:On x y) (q:On u v) (a:x<z) (b:z<u) :
    On z (height z) /\ y<height z /\ height z<v.
Proof.
  pose proof (proj1 (increasing_law p q) (ltac:(lra))) as yv.
  destruct (proj1 p) as [x0 [x1 [y0 y1]]]. destruct (proj1 q) as [u0 [u1 [v0 v1]]].
  assert (wy:World z y) by (repeat split;lra).
  assert (wv:World z v) by (repeat split;lra).
  assert (g:0<OldCommonCell.eval rival z y).
  { pose proof (proj1 (slopes_law _ _ _ _ (proj1 p) wy)).
    pose proof (difference_law x y z y) as f. rewrite (proj2 p) in f. nra. }
  assert (h:OldCommonCell.eval rival z v<0).
  { pose proof (proj1 (slopes_law _ _ _ _ wv (proj1 q))).
    pose proof (difference_law z v u v) as f. rewrite (proj2 q) in f. nra. }
  assert (cont:continuity (OldCommonCell.eval rival z)).
  { intro t. unfold OldCommonCell.eval. reg. }
  destruct (IVT_cor _ _ _ cont (Rlt_le _ _ yv) (ltac:(nra))) as [j [[lo hi] f]].
  assert (m:On z j) by (split;[repeat split;lra|exact f]).
  rewrite (height_law z j m). exact (conj m (conj (proj1 (increasing_law p m) a) (proj1 (increasing_law m q) b))).
Qed.
