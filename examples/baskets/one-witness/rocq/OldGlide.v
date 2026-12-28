From Stdlib Require Import ZArith Reals Lra Lia.
Require Import OldLens OldLattice OldCommonCell OldSamePoint OldMotionArc.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation abs := Rabs.

Definition linear (a b x u t : K) :=
  x + (t-a)*((u-x)/(b-a)).

Definition before (c t : K) :=
  (t+c-abs (t-c))/2.

Definition after (c t : K) :=
  (t+c+abs (t-c))/2.

Definition Gap (view : Plan) (x u:K) := exists j:Z, ShowCut view j /\ x<wall j /\ wall j<u.
Definition Rising (a b:K) (f:K->K) :=
  forall s t:K, a<=s -> s<t -> t<=b -> f s<f t.
Definition Travel (view : Plan) (a b x u:K) :=
  exists f:K->K, continuity f /\ f a=x /\ f b=u /\ Rising a b f /\
    forall t:K, a<=t -> t<=b -> MatchAt view t (f t) (height (f t)).

Theorem within_law {view : Plan} (x u y v t z:K) (p:Same view x u) (q:Same view y v)
    (free:~Gap view x y) (a:x<t) (b:t<y) (c:u<z) (d:z<v) : Same view t z.
Proof.
  intros i kept. destruct (Rle_dec (wall i) x) as [h|h].
  - pose proof (proj1 (proj2 (p i kept)) h) as f. split;split;intro;lra.
  - assert (g:y<=wall i).
    { destruct (Rle_dec y (wall i));auto. exfalso. apply free. exists i. split;[exact kept|]. split;lra. }
    pose proof (proj1 (proj1 (q i kept)) g) as f. split;split;intro;lra.
Qed.

Theorem linear_law (a b x u:K) (h:a<b) (w:x<u) :
    continuity (linear a b x u) /\ linear a b x u a=x /\ linear a b x u b=u /\
    Rising a b (linear a b x u).
Proof.
  assert (p:0<b-a) by lra.
  split. intro t. unfold linear. reg.
  split. unfold linear. field;lra.
  split. unfold linear. field;lra.
  intros s t _ st _. unfold linear.
  assert (m:0<(u-x)/(b-a)) by (apply Rdiv_lt_0_compat;lra).
  assert (j:0<(t-s)*((u-x)/(b-a))) by (apply Rmult_lt_0_compat;lra).
  lra.
Qed.

Theorem straight_law {view : Plan} (a b x y u v:K)
    (lo:0<=a) (ab:a<b) (hi:b<=1)
    (p:MatchAt view a x y) (q:MatchAt view b u v) (xu:x<u)
    (gx:~Gap view (posX a) (posX b)) (gy:~Gap view (posY a) (posY b)) : Travel view a b x u.
Proof.
  destruct (linear_law a b x u ab xu) as [cf [l [r inc]]].
  exists (linear a b x u). split. exact cf. split. exact l. split. exact r. split. exact inc.
  intros t left right.
  destruct (Req_dec t a) as [e|e]. rewrite e,l,(height_law _ _ (proj1 p)). exact p.
  destruct (Req_dec t b) as [k|k]. rewrite k,r,(height_law _ _ (proj1 q)). exact q.
  assert (at0:a<t) by lra. assert (tb:t<b) by lra.
  destruct (progress_law a t lo at0 (ltac:(lra))) as [lx ly].
  destruct (progress_law t b (ltac:(lra)) tb hi) as [rx ry].
  pose proof (inc a t (Rle_refl _) at0 right) as f.
  pose proof (inc t b left tb (Rle_refl _)) as g.
  rewrite l in f. rewrite r in g.
  destruct (between_law _ _ _ _ _ (proj1 p) (proj1 q) f g) as [ok [ll rr]].
  exact (conj ok (conj
    (within_law _ _ _ _ _ _ (proj1 (proj2 p)) (proj1 (proj2 q)) gx lx rx f g)
    (within_law _ _ _ _ _ _ (proj2 (proj2 p)) (proj2 (proj2 q)) gy ly ry ll rr))).
Qed.

Definition glue (f g:K->K) (c t:K) := f (before c t) + g (after c t) - f c.

Theorem join_law (f g:K->K) (c:K) (hf:continuity f) (hg:continuity g) (e:f c=g c) :
    continuity (glue f g c) /\ (forall t,t<=c -> glue f g c t=f t) /\
      (forall t,c<=t -> glue f g c t=g t).
Proof.
  assert (cf:continuity (before c)) by (intro t;unfold before,Rdiv;reg).
  assert (cg:continuity (after c)) by (intro t;unfold after,Rdiv;reg).
  split.
  - intro t. unfold glue. apply continuity_pt_minus.
    + apply continuity_pt_plus.
      * exact (continuity_comp _ _ cf hf t).
      * exact (continuity_comp _ _ cg hg t).
    + apply continuity_pt_const. red. reflexivity.
  - split;intros t h;unfold glue,before,after.
    + rewrite Rabs_left1 by lra.
      replace ((t+c- -(t-c))/2) with t by lra.
      replace ((t+c+ -(t-c))/2) with c by lra. lra.
    + rewrite Rabs_right by lra.
      replace ((t+c-(t-c))/2) with c by lra.
      replace ((t+c+(t-c))/2) with t by lra. lra.
Qed.

Theorem glue_law {view : Plan} (a c b x u z:K) (ac:a<c) (cb:c<b)
    (p:Travel view a c x u) (q:Travel view c b u z) : Travel view a b x z.
Proof.
  destruct p as [f [hf [fa [fc [if0 mf]]]]].
  destruct q as [g [hg [gc [gb [ig mg]]]]].
  destruct (join_law f g c hf hg (ltac:(congruence))) as [ct [l r]].
  exists (glue f g c). split. exact ct.
  split. rewrite l;auto;lra.
  split. rewrite r;auto;lra.
  split.
  - intros i j ai ij jb. destruct (Rle_dec j c) as [h|h].
    + rewrite !l by lra. exact (if0 _ _ ai ij h).
    + destruct (Rle_dec c i) as [k|k].
      * rewrite !r by lra. exact (ig _ _ k ij jb).
      * rewrite l,r by lra.
        pose proof (if0 i c ai (ltac:(lra)) (Rle_refl _)).
        pose proof (ig c j (Rle_refl _) (ltac:(lra)) jb). lra.
  - intros t lo hi. destruct (Rle_dec t c).
    + rewrite l by lra. apply mf;lra.
    + rewrite r by lra. apply mg;lra.
Qed.
