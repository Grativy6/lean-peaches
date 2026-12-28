From Stdlib Require Import ZArith Reals Lia Lra.
Require Import PairStrips PairWholeGrid.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation embed := IZR.

Definition eval (c : Curve) (x y : K) :=
  (embed (aa c)*x+embed (bb c)*y+embed (dd c))*x +
    (embed (cc c)*y+embed (ee c))*y + embed (ff c).

Definition wall (k i : Num) :=
  embed (2*i+1)%Z / embed (2*k)%Z.

Definition disc (c : Curve) :=
  (bb c * bb c - 4 * aa c * cc c)%Z.

Definition det (c : Curve) :=
  (4*aa c*cc c*ff c + bb c*dd c*ee c - aa c*ee c*ee c - cc c*dd c*dd c - bb c*bb c*ff c)%Z.

Definition InRange (x y : R) :=
  844 <= x /\ x <= 846 /\ -86620651 <= 1000000*y /\ 1000000*y <= -86168726.

Definition InCell (k i j : Z) (x y : R) :=
  2*IZR i-1 <= 2*IZR k*x /\ 2*IZR k*x <= 2*IZR i+1 /\ 2*IZR j-1 <= 2*IZR k*y /\ 2*IZR k*y <= 2*IZR j+1.

Definition Interior (k i j : Z) (x y : R) :=
  2*IZR i-1 < 2*IZR k*x /\ 2*IZR k*x < 2*IZR i+1 /\ 2*IZR j-1 < 2*IZR k*y /\ 2*IZR k*y < 2*IZR j+1.

Definition World (x y:R) := 838<=x /\ x<=852 /\ -89<=y /\ y<=-84.
Definition Together (x y:R) :=
  (eval original x y<0 /\ eval rival x y<0) \/ (0<eval original x y /\ 0<eval rival x y).

Theorem shapes_law : (0 < disc original)%Z /\ (disc rival < 0)%Z /\
    det original <> 0%Z /\ det rival <> 0%Z.
Proof. repeat split;vm_compute;discriminate || reflexivity. Qed.

Theorem vertex_law (c:Curve) (i j k:Z) (hk:(1<=k)%Z) :
    IZR (value c (2*i+1)%Z (2*j+1)%Z (2*k)%Z) = (2*IZR k)^2 * eval c (wall k i) (wall k j).
Proof.
  assert (h:0<IZR k) by (apply IZR_lt;lia).
  unfold value,eval,wall.
  repeat first [rewrite plus_IZR|rewrite mult_IZR]. field. lra.
Qed.

Theorem lift_law (i j k:Z) (hk:(1<=k)%Z) (dig:Digit k) (r:rows k j)
    (g:onGrid k i j) : Together (wall k i) (wall k j).
Proof.
  assert (h:0<IZR k) by (apply IZR_lt;lia).
  assert (m:0<(2*IZR k)^2) by nra.
  destruct (aligned_law k i j dig r g) as [[a b]|[a b]].
  - left. apply IZR_lt in a,b. rewrite (vertex_law _ _ _ _ hk) in a. rewrite (vertex_law _ _ _ _ hk) in b.
    split;apply (Rmult_lt_reg_l _ _ _ m);rewrite Rmult_0_r;assumption.
  - right. apply IZR_lt in a,b. rewrite (vertex_law _ _ _ _ hk) in a. rewrite (vertex_law _ _ _ _ hk) in b.
    split;apply (Rmult_lt_reg_l _ _ _ m);rewrite Rmult_0_r;assumption.
Qed.

Theorem ordered_law (x y u v:R) (p:World x y) (q:World u v)
    (hx:x<=u) (hy:v<=y) : eval original x y <= eval original u v.
Proof.
  destruct p as [a1 [a2 [a3 a4]]]. destruct q as [b1 [b2 [b3 b4]]].
  assert (xx:0<=(u-x)*(290*(x+u)-1623*v-198825)) by (apply Rmult_le_pos;lra).
  assert (yy:0<=(y-v)*(1623*x+245*(y+v)-274110)) by (apply Rmult_le_pos;lra).
  unfold eval,original. cbn [conic aa bb cc dd ee ff fst snd]. lra.
Qed.

Theorem range_law (x y:R) (k i j u v:Z)
    (hk:(1<=k)%Z) (dig:Digit k) (ok:InRange x y) (cell:InCell k i j x y)
    (u0:(i-1<=u)%Z) (u1:(u<=i)%Z) (v0:(j-1<=v)%Z) (v1:(v<=j)%Z) :
    World (wall k u) (wall k v) /\ Together (wall k u) (wall k v).
Proof.
  pose proof (IZR_le _ _ hk) as r. assert (pos:0<2*IZR k) by lra.
  assert (g:onGrid k u v /\ rows k v).
  { destruct ok as [a [b [c d]]]. destruct cell as [ix [jx [iy jy]]].
    apply IZR_le in u0,u1,v0,v1. rewrite minus_IZR in u0,v0.
    assert (xl:=Rmult_le_compat_l _ _ _ (Rlt_le _ _ pos) a).
    assert (xu:=Rmult_le_compat_l _ _ _ (Rlt_le _ _ pos) b).
    assert (yl:=Rmult_le_compat_l _ _ _ (Rlt_le _ _ pos) c).
    assert (yu:=Rmult_le_compat_l _ _ _ (Rlt_le _ _ pos) d).
    unfold onGrid,rows. repeat split;apply le_IZR;
      repeat first [rewrite minus_IZR|rewrite mult_IZR|rewrite plus_IZR];lra. }
  split.
  - destruct (proj1 g) as [a [b [c d]]]. apply IZR_le in a,b,c,d.
    unfold World,wall.
    repeat first [rewrite mult_IZR in *|rewrite plus_IZR in *].
    assert (cancel:forall w:R, w/(2*IZR k)*(2*IZR k)=w) by (intros;field;lra).
    repeat split;apply (Rmult_le_reg_r _ _ _ pos);rewrite cancel;assumption.
  - exact (lift_law u v k hk dig (proj2 g) (proj1 g)).
Qed.

Theorem crossing_law (k i j:Z) (hk:(1<=k)%Z) (dig:Digit k) (x y:R)
    (ok:InRange x y) (trueFit:eval original x y=0) (cell:InCell k i j x y) :
    eval rival (wall k (i-1)%Z) (wall k j) < 0 /\
    0 < eval rival (wall k i) (wall k (j-1)%Z).
Proof.
  assert (pos:0<2*IZR k) by (pose proof (IZR_le _ _ hk);lra).
  destruct (range_law x y k i j (i-1)%Z j hk dig ok cell (ltac:(lia)) (ltac:(lia))
    (ltac:(lia)) (ltac:(lia))) as [a h].
  destruct (range_law x y k i j i (j-1)%Z hk dig ok cell (ltac:(lia)) (ltac:(lia))
    (ltac:(lia)) (ltac:(lia))) as [b g].
  destruct ok as [p [q [r s]]].
  assert (here: World x y) by (repeat split;lra).
  destruct cell as [ix [jx [iy jy]]].
  assert (bounds:forall w:R,forall t:Z, 2*IZR t-1<=2*IZR k*w -> 2*IZR k*w<=2*IZR t+1 ->
         wall k (t-1)%Z<=w /\ w<=wall k t).
  { intros w t l u. unfold wall. repeat first [rewrite plus_IZR|rewrite mult_IZR|rewrite minus_IZR].
    assert (cancel:forall v:R,v/(2*IZR k)*(2*IZR k)=v) by (intros;field;lra).
    split;apply (Rmult_le_reg_r _ _ _ pos);rewrite cancel;lra. }
  destruct (bounds x i ix jx) as [a1 a2]. destruct (bounds y j iy jy) as [b1 b2].
  pose proof (ordered_law _ _ _ _ a here a1 b2).
  pose proof (ordered_law _ _ _ _ here b a2 b1).
  destruct h,g;split;lra.
Qed.

Definition moveX (k i:Z) (w:R) := wall k (i-1)%Z+w/IZR k.
Definition moveY (k j:Z) (w:R) := wall k j-w/IZR k.

Theorem path_law (k i j:Z) (hk:(1<=k)%Z) (w:R) (lo:0<w) (hi:w<1) :
    Interior k i j (moveX k i w) (moveY k j w).
Proof.
  assert (pos:0<IZR k) by (apply IZR_lt;lia).
  assert (hx:2*IZR k*moveX k i w=2*IZR i-1+2*w).
  { unfold moveX,wall. rewrite !plus_IZR,!mult_IZR,!minus_IZR. field;lra. }
  assert (hy:2*IZR k*moveY k j w=2*IZR j+1-2*w).
  { unfold moveY,wall. rewrite !plus_IZR,!mult_IZR. field;lra. }
  unfold Interior. rewrite hx,hy. repeat split;lra.
Qed.

Theorem mimic_law (k i j:Z) (hk:(1<=k)%Z) (dig:Digit k) (x y:R)
    (ok:InRange x y) (trueFit:eval original x y=0) (cell:InCell k i j x y) :
    exists u v:R, Interior k i j u v /\ eval rival u v=0.
Proof.
  assert (pos:0<IZR k) by (apply IZR_lt;lia).
  destruct (crossing_law k i j hk dig x y ok trueFit cell) as [neg gt].
  set (g:=fun w:R => eval rival (moveX k i w) (moveY k j w)).
  assert (cont:continuity g).
  { unfold g,eval,moveX,moveY,Rdiv. intro t. reg. }
  assert (a:g 0<0).
  { unfold g,moveX,moveY. replace (0/IZR k) with 0 by (field;lra).
    rewrite Rplus_0_r,Rminus_0_r. exact neg. }
  assert (b:g 1>0).
  { unfold g. replace (moveX k i 1) with (wall k i).
    - replace (moveY k j 1) with (wall k (j-1)%Z).
      + exact gt.
      + unfold moveY,wall. repeat first [rewrite plus_IZR|rewrite mult_IZR|rewrite minus_IZR]. field;lra.
    - unfold moveX,wall. repeat first [rewrite plus_IZR|rewrite mult_IZR|rewrite minus_IZR]. field;lra. }
  destruct (IVT g 0 1 cont Rlt_0_1 a b) as [w [[l r] z]].
  assert (pl:0<w) by (destruct (Req_dec w 0);[subst;lra|lra]).
  assert (ph:w<1) by (destruct (Req_dec w 1);[subst;lra|lra]).
  exists (moveX k i w),(moveY k j w).
  exact (conj (path_law _ _ _ hk w pl ph) z).
Qed.
