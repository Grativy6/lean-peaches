From Stdlib Require Import ZArith Reals Lra Lia.
Require Import OldLens OldLattice OldCommonCell OldSamePoint OldMotionArc OldGlide.
Open Scope R_scope.
Local Abbreviation K := R.



Theorem gap_law (view:Plan) (x y:K) : Gap view x y \/ ~Gap view x y.
Proof.
  destruct (archimed (2000000*x)) as [a b].
  set (i:=up (2000000*x)) in *.
  assert (base: x<wall i) by (unfold wall;lra).
  assert (lo:forall j, x<wall j -> (i<=j)%Z).
  { intros j h. destruct (Z_le_dec i j);[assumption|].
    assert (le:(j<=i-1)%Z) by lia.
    apply IZR_le in le. rewrite minus_IZR in le. unfold wall in h. lra. }
  destruct (visible_dec view i) as [live|absent].
  - destruct (Rlt_dec (wall i) y) as [good|bad].
    + left. exists i;auto.
    + right. intros [j [_ [p q]]]. pose proof (wall_law _ _ (lo _ p)). lra.
  - assert (seen:ShowCut view (i+1)%Z) by (destruct (adjacent_law view i);tauto).
    destruct (Rlt_dec (wall (i+1)%Z) y) as [good|bad].
    + left. exists (i+1)%Z. pose proof (wall_law i (i+1)%Z (ltac:(lia))). split;[assumption|]. split;lra.
    + right. intros [j [g [p q]]].
      assert (j<>i) by (intro e;subst;tauto).
      pose proof (lo _ p). pose proof (wall_law (i+1)%Z j (ltac:(lia))). lra.
Qed.

Theorem meeting_law (a b c:K) (f g:K->K) (cont:continuity g)
    (agree:forall t,0<=t -> t<=1 -> g t=f t) (lo:0<=a) (ab:a<b) (hi:b<=1)
    (x:f a<c) (y:c<f b) : exists t, a<t /\ t<b /\ f t=c.
Proof.
  pose proof (agree a lo (ltac:(lra))) as u.
  pose proof (agree b (ltac:(lra)) hi) as v.
  set (h:=fun t => g t-c).
  assert (ok:continuity h).
  { intro t. unfold h. apply continuity_pt_minus. exact (cont t).
    apply continuity_pt_const. red. reflexivity. }
  assert (h1:h a<0) by (unfold h;lra).
  assert (h2:h b>0) by (unfold h;lra).
  destruct (IVT h a b ok ab h1 h2) as [t [[l r] hit]].
  unfold h in hit. exists t.
  split. destruct (Req_dec t a);[subst;lra|lra].
  split. destruct (Req_dec t b);[subst;lra|lra].
  rewrite <-agree;lra.
Qed.

Theorem separator_law {view : Plan} (a b x y t u:K) (j:Z) (kept : ShowCut view j)
    (l:a<wall j) (r:wall j<b) (p:Same view a x) (q:Same view b y)
    (w:Same view t u) (eq:t=wall j) : x<u /\ u<y.
Proof.
  pose proof (proj2 (p j kept)) as one. pose proof (proj1 (q j kept)) as two.
  pose proof (proj1 (proj2 (w j kept)) (ltac:(lra))) as h.
  pose proof (proj1 (proj1 (w j kept)) (ltac:(lra))) as k. split;lra.
Qed.

Theorem indices_law (x y:K) (i j k:Z) (a:wall i<=x) (b:y<=wall k)
    (p:x<wall j) (q:wall j<y) : (i<j<k)%Z.
Proof.
  destruct (Z_le_dec j i) as [bad|h]. pose proof (wall_law _ _ bad). lra.
  destruct (Z_le_dec k j) as [bad|g]. pose proof (wall_law _ _ bad). lra. lia.
Qed.

Theorem travel_law {view : Plan} (safe : Clean view) (n:nat) (a b x y u v:K) (i j k l:Z)
    (lo:0<=a) (ab:a<b) (hi:b<=1)
    (p:MatchAt view a x y) (q:MatchAt view b u v) (xu:x<u)
    (xl:wall i<=posX a) (xh:posX b<=wall j)
    (yl:wall k<=posY a) (yh:posY b<=wall l)
    (size:(j-i+(l-k)<Z.of_nat n)%Z) : Travel view a b x u.
Proof.
  revert a b x y u v i j k l lo ab hi p q xu xl xh yl yh size.
  induction n as [|n ih];intros a b x y u v i j k l lo ab hi p q xu xl xh yl yh size.
  - destruct (progress_law a b lo ab hi) as [h g].
    destruct (Z_le_dec j i) as [bad|z]. pose proof (wall_law _ _ bad). lra.
    destruct (Z_le_dec l k) as [bad|w]. pose proof (wall_law _ _ bad). lra. lia.
  - destruct (gap_law view (posX a) (posX b)) as [[d [kept [h1 h2]]]|gx].
    + destruct (meeting_law a b (wall d) posX trueX (proj1 continuous_law)
        (fun t h w => proj1 (source_law t h w)) lo ab hi h1 h2) as [m [am [mb eq]]].
      destruct (point_law safe m (ltac:(lra)) (ltac:(lra))) as [x0 [y0 mid]].
      destruct (separator_law _ _ _ _ _ _ d kept h1 h2 (proj1 (proj2 p))
        (proj1 (proj2 q)) (proj1 (proj2 mid)) eq) as [xx xu0].
      destruct (indices_law _ _ i d j xl xh h1 h2) as [b1 b2].
      pose proof (proj2 (progress_law a m lo am (ltac:(lra)))) as g1.
      pose proof (proj2 (progress_law m b (ltac:(lra)) mb hi)) as g2.
      apply (glue_law a m b x x0 u am mb).
      * apply (ih a m x y x0 y0 i d k l);first [assumption|lra|lia].
      * apply (ih m b x0 y0 u v d j k l);first [assumption|lra|lia].
    + destruct (gap_law view (posY a) (posY b)) as [[d [kept [h1 h2]]]|gy].
      * destruct (meeting_law a b (wall d) posY trueY (proj1 (proj2 continuous_law))
          (fun t h w => proj2 (source_law t h w)) lo ab hi h1 h2) as [m [am [mb eq]]].
        destruct (point_law safe m (ltac:(lra)) (ltac:(lra))) as [x0 [y0 mid]].
        destruct (separator_law _ _ _ _ _ _ d kept h1 h2 (proj2 (proj2 p))
          (proj2 (proj2 q)) (proj2 (proj2 mid)) eq) as [yy yv].
        pose proof (proj2 (increasing_law (proj1 p) (proj1 mid)) yy) as xx.
        pose proof (proj2 (increasing_law (proj1 mid) (proj1 q)) yv) as xu0.
        destruct (indices_law _ _ k d l yl yh h1 h2) as [b1 b2].
        pose proof (proj1 (progress_law a m lo am (ltac:(lra)))) as g1.
        pose proof (proj1 (progress_law m b (ltac:(lra)) mb hi)) as g2.
        apply (glue_law a m b x x0 u am mb).
        -- apply (ih a m x y x0 y0 i j k d);first [assumption|lra|lia].
        -- apply (ih m b x0 y0 u v i j d l);first [assumption|lra|lia].
      * exact (straight_law _ _ _ _ _ _ lo ab hi p q xu gx gy).
Qed.
