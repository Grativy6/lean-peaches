From Stdlib Require Import ZArith Ring Lia Bool.
Require Import PairStrips.
Open Scope Z_scope.

Definition factorX (c : Curve) (x t y z : Num) :=
  aa c*(t+x)+bb c*y+dd c*z.

Theorem scale_law (c:Curve) (x y z m:Z) :
    value c (m*x) (m*y) (m*z) = m*m*value c x y z.
Proof. unfold value. ring. Qed.

Theorem blend_law (c:Curve) (x y u v z s t:Z) :
    value c (s*x+t*u) (s*y+t*v) ((s+t)*z) =
      s*s*value c x y z + t*t*value c u v z + s*t*polar c x y u v z.
Proof. unfold value,polar. ring. Qed.

Theorem interpolate_law (c:Curve) (k l h a m b j v:Z) :
    let x := leftX a m b l + j in
    let u := leftX a m b h + j in
    let z := 2*k*m in
    (h-l)*(h-l)*value c (leftX a m b v + j) (rowY m v) z =
       (h-v)*(h-v)*value c x (rowY m l) z + (v-l)*(v-l)*value c u (rowY m h) z +
       (h-v)*(v-l)*polar c x (rowY m l) u (rowY m h) z.
Proof.
  intros x u z. rewrite <-scale_law,<-blend_law.
  replace ((h-l)*(leftX a m b v+j)) with ((h-v)*x+(v-l)*u) by (unfold x,u,leftX;ring).
  replace ((h-l)*rowY m v) with ((h-v)*rowY m l+(v-l)*rowY m h) by (unfold rowY;ring).
  replace (h-v+(v-l)) with (h-l) by ring. reflexivity.
Qed.

Theorem same_sign_law (a b c d r t:Z) (hr:0<=r) (ht:0<=t) (h:0<r+t)
    (eq:(r+t)*(r+t)*d = r*r*a+t*t*b+r*t*c) (pa:0<a) (pb:0<b) (pc:0<c) : 0<d.
Proof.
  assert (0<=r*r*a) by (apply Z.mul_nonneg_nonneg;nia).
  assert (0<=t*t*b) by (apply Z.mul_nonneg_nonneg;nia).
  assert (0<=r*t*c) by (apply Z.mul_nonneg_nonneg;nia).
  assert (p:0<(r+t)*(r+t)*d).
  { destruct (Z_lt_dec 0 r).
    - assert (0<r*r*a) by (apply Z.mul_pos_pos;nia). lia.
    - assert (0<t*t*b) by (apply Z.mul_pos_pos;nia). lia. }
  assert (0<(r+t)*(r+t)) by nia. nia.
Qed.

Theorem line_law (c:Curve) (k l h a m b v:Z)
    (cert:straddles c (leftX a m b l) (rowY m l) (leftX a m b h) (rowY m h) (2*k*m) = true)
    (hl:l<=v) (hh:v<=h) (pos:l<h) :
    value c (leftX a m b v) (rowY m v) (2*k*m) < 0 /\
    0 < value c (leftX a m b v+2) (rowY m v) (2*k*m).
Proof.
  unfold straddles,ends,starts,ltN,bothB in cert.
  repeat rewrite andb_true_iff in cert. repeat rewrite Z.ltb_lt in cert.
  destruct cert as [[a1 [a2 a3]] [b1 [b2 b3]]].
  split.
  - pose proof (interpolate_law c k l h a m b 0 v) as e. cbv zeta in e. rewrite !Z.add_0_r in e.
    enough (0 < - value c (leftX a m b v) (rowY m v) (2*k*m)) by lia.
    eapply (same_sign_law (-value c (leftX a m b l) (rowY m l) (2*k*m))
      (-value c (leftX a m b h) (rowY m h) (2*k*m))
      (-polar c (leftX a m b l) (rowY m l) (leftX a m b h) (rowY m h) (2*k*m)) _ (h-v) (v-l)).
    all:try lia.
  - refine (same_sign_law _ _ _ _ (h-v) (v-l) (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) _ b1 b2 b3).
    replace (h-v+(v-l)) with (h-l) by lia. exact (interpolate_law c k l h a m b 2 v).
Qed.

Theorem order_law (c:Curve) (kind:c=original \/ c=rival)
    (x t y z:Z) (hx:838*z<=x) (mid:x<=t) (ht:t<=852*z)
    (hy:(-89)*z<=y) (hu:y<=(-84)*z) (hz:0<z) :
    value c x y z <= value c t y z.
Proof.
  assert (delta:value c t y z-value c x y z = (t-x)*factorX c x t y z) by (unfold value,factorX;ring).
  assert (g:0<=factorX c x t y z).
  { destruct kind as [-> | ->]; unfold factorX,original,rival;
     cbn [aa bb dd conic fst snd];lia. }
  assert (0<=(t-x)*factorX c x t y z) by (apply Z.mul_nonneg_nonneg;lia). lia.
Qed.

Theorem strip_law (k l h a m b u v:Z) (hk:0<k) (hl:l<=v) (hh:v<=h)
    (scope:onGrid k u v) (test:strip k l h a m b=true) : aligned k u v.
Proof.
  unfold strip,bothB,ltN,leN in test. repeat rewrite andb_true_iff in test.
  repeat rewrite Z.ltb_lt in test. repeat rewrite Z.leb_le in test.
  destruct test as [pos [p [a0 [xlo [xhi [ic ec]]]]]].
  pose proof (line_law original k l h a m b v ic hl hh pos) as hs.
  pose proof (line_law rival k l h a m b v ec hl hh pos) as es.
  set (z:=2*k*m) in *. set (x:=m*(2*u+1)). set (y:=rowY m v) in *.
  set (f:=leftX a m b v) in *.
  assert (ss:0<z) by (unfold z;nia).
  assert (bl:838*z<=f) by (unfold f,leftX;unfold leftX in xlo;nia).
  assert (bu:f+2<=852*z) by (unfold f,leftX;unfold leftX in xhi;nia).
  destruct scope as [i1 [i2 [i3 i4]]].
  assert (xl:838*z<=x) by (unfold z,x;nia).
  assert (xh:x<=852*z) by (unfold z,x;nia).
  assert (yl:(-89)*z<=y) by (unfold z,y,rowY;nia).
  assert (yh:y<=(-84)*z) by (unfold z,y,rowY;nia).
  assert (scale:forall c:Curve,value c x y z=m*m*value c (2*u+1) (2*v+1) (2*k)).
  { intro c. unfold z,x,y,rowY. replace (2*k*m) with (m*(2*k)) by ring. apply scale_law. }
  assert (mp:0<m*m) by nia.
  destruct (Z_le_dec (m*u) (a*v+b)) as [side|side].
  - assert (e:x<=f) by (unfold x,f,leftX;nia).
    assert (less:forall c:Curve,c=original \/ c=rival -> value c f y z < 0 ->
        value c (2*u+1) (2*v+1) (2*k)<0).
    { intros c kind atLine. pose proof (order_law c kind x f y z xl e (ltac:(lia)) yl yh ss) as g.
      rewrite scale in g. nia. }
    left. split. exact (less original (or_introl eq_refl) (proj1 hs)).
    exact (less rival (or_intror eq_refl) (proj1 es)).
  - assert (e:f+2<=x) by (unfold x,f,leftX;nia).
    assert (more:forall c:Curve,c=original \/ c=rival -> 0<value c (f+2) y z ->
        0<value c (2*u+1) (2*v+1) (2*k)).
    { intros c kind atLine. pose proof (order_law c kind (f+2) x y z (ltac:(lia)) e xh yl yh ss) as g.
      rewrite scale in g. nia. }
    right. split. exact (more original (or_introl eq_refl) (proj2 hs)).
    exact (more rival (or_intror eq_refl) (proj2 es)).
Qed.

Theorem tree_law (k l h u v:Z) (hk:0<k) (hl:l<=v) (hh:v<=h)
    (scope:onGrid k u v) (t:Cover) (valid:check k l h t = true) : aligned k u v.
Proof.
  revert l h hl hh valid. induction t as [a m b|j first left0 last right0]; intros l h hl hh valid.
  - exact (strip_law k l h a m b u v hk hl hh scope valid).
  - cbn [check] in valid. apply (proj1 (andb_true_iff _ _)) in valid.
    destruct (Z_le_dec v j) as [z|z].
    + exact (left0 l j hl z (proj1 valid)).
    + exact (right0 (j+1) h (ltac:(lia)) hh (proj2 valid)).
Qed.
