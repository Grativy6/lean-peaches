From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation mkQ := (ClockAlgebra.mkQ R).
Local Abbreviation qa := (ClockAlgebra.qa R).
Local Abbreviation qb := (ClockAlgebra.qb R).
Local Abbreviation qc := (ClockAlgebra.qc R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).
Local Abbreviation p1 := (ClockAlgebra.p1 R Rplus Rmult).
Local Abbreviation p2 := (ClockAlgebra.p2 R Rplus Rmult).
Local Abbreviation p3 := (ClockAlgebra.p3 R Rplus Rmult).
Local Abbreviation p4 := (ClockAlgebra.p4 R Rplus Rmult).
Local Abbreviation m0 := (ClockAlgebra.m0 R Rmult).
Local Abbreviation m1 := (ClockAlgebra.m1 R Rplus Rmult).
Local Abbreviation m2 := (ClockAlgebra.m2 R Rplus Rmult).
Local Abbreviation m3 := (ClockAlgebra.m3 R Rplus Rmult).
Local Abbreviation m4 := (ClockAlgebra.m4 R Rmult).
Local Abbreviation mix := (ClockAlgebra.mix R Rmult Rminus).

Definition numX : Q :=
  mkQ 1117906717836720 938082390840 220085019.

Definition numY : Q :=
  mkQ (-114726784278288) 652213807728 (-119305347).

Definition base : Q :=
  mkQ 1324473818080 (-620267928) (-988036).

Definition cross (p q d : Q) (t : K) :=
  val p t*val base t - val q t*val d t.

Definition ratio (p d : Q) (t : K) :=
  val p t / val d t.

Definition Three (f:K->K) := exists a b c:K, a<b /\ b<c /\ f a=0 /\ f b=0 /\ f c=0.
Definition Five (f:K->K) :=
  exists a b c d e:K, a<b /\ b<c /\ c<d /\ d<e /\ f a=0 /\ f b=0 /\ f c=0 /\ f d=0 /\ f e=0.

Definition Identical (p q d:Q) :=
  forall t:K, qa base*val p t=qa d*val numX t /\ qa base*val q t=qa d*val numY t /\
    qa base*val d t=qa d*val base t.

Local Lemma strip (x y z:K) (u:x<y) (h:(y-x)*z=0) : z=0.
Proof. destruct (Rmult_integral _ _ h);lra. Qed.

Theorem linear_law (a b u v:K) (uv:u<v) (x:p1 a b u=0) (y:p1 a b v=0) : a=0 /\ b=0.
Proof.
  pose proof (first_law R 0 1 Rplus Rmult Rminus Ropp RTheory a b u v) as h.
  rewrite x,y in h. assert (k:b=0) by (apply (strip u v);lra).
  unfold ClockAlgebra.p1 in x. rewrite k in x. split;lra.
Qed.

Theorem quadratic_law (a b c u v w:K) (uv:u<v) (vw:v<w)
    (x:p2 a b c u=0) (y:p2 a b c v=0) (z:p2 a b c w=0) :
    a=0 /\ b=0 /\ c=0.
Proof.
  assert (step:forall t:K,u<t -> p2 a b c t=0 -> p1 (p1 b c u) c t=0).
  { intros t s h. apply (strip u t _ s).
    rewrite <- (second_law R 0 1 Rplus Rmult Rminus Ropp RTheory a),h,x. ring. }
  destruct (linear_law _ _ _ _ vw (step v uv y) (step w (ltac:(lra)) z)) as [g f].
  unfold ClockAlgebra.p2 in x. rewrite g in x. unfold ClockAlgebra.p1 in g.
  rewrite f in g. repeat split;lra.
Qed.

Theorem cubic_law (a b c d u v w x:K) (uv:u<v) (vw:v<w) (wx:w<x)
    (p:p3 a b c d u=0) (q:p3 a b c d v=0) (r:p3 a b c d w=0) (s:p3 a b c d x=0) :
    a=0 /\ b=0 /\ c=0 /\ d=0.
Proof.
  assert (step:forall t:K,u<t -> p3 a b c d t=0 -> p2 (p2 b c d u) (p1 c d u) d t=0).
  { intros t m h. apply (strip u t _ m).
    rewrite <- (third_law R 0 1 Rplus Rmult Rminus Ropp RTheory a),h,p. ring. }
  destruct (quadratic_law _ _ _ _ _ _ vw wx (step v uv q)
    (step w (ltac:(lra)) r) (step x (ltac:(lra)) s)) as [f [g j]].
  unfold ClockAlgebra.p3 in p. rewrite f in p.
  unfold ClockAlgebra.p2 in f. rewrite g in f.
  unfold ClockAlgebra.p1 in g. rewrite j in g. repeat split;lra.
Qed.

Theorem quartic_law (a b c d e:K) (z:Five (p4 a b c d e)) :
    a=0 /\ b=0 /\ c=0 /\ d=0 /\ e=0.
Proof.
  destruct z as [u [v [w [x [y [uv [vw [wx [xy [h1 [h2 [h3 [h4 h5]]]]]]]]]]]]].
  assert (step:forall t:K,u<t -> p4 a b c d e t=0 -> p3 (p3 b c d e u) (p2 c d e u) (p1 d e u) e t=0).
  { intros t m h. apply (strip u t _ m).
    rewrite <- (fourth_law R 0 1 Rplus Rmult Rminus Ropp RTheory a),h,h1. ring. }
  destruct (cubic_law _ _ _ _ _ _ _ _ vw wx xy (step v uv h2)
    (step w (ltac:(lra)) h3) (step x (ltac:(lra)) h4) (step y (ltac:(lra)) h5)) as [f [g [j k]]].
  unfold ClockAlgebra.p4 in h1. rewrite f in h1.
  unfold ClockAlgebra.p3 in f. rewrite g in f.
  unfold ClockAlgebra.p2 in g. rewrite j in g.
  unfold ClockAlgebra.p1 in j. rewrite k in j. repeat split;lra.
Qed.

Theorem joint_law (p d:Q) (knots:Five (cross p numX d)) :
    (forall t:K,qa base*val p t=qa d*val numX t) /\
    (forall t:K,qa base*val d t=qa d*val base t).
Proof.
  unfold cross,Five in knots. setoid_rewrite (products_law R 0 1 Rplus Rmult Rminus Ropp RTheory) in knots.
  destruct (quartic_law (m0 p base-m0 numX d) (m1 p base-m1 numX d)
    (m2 p base-m2 numX d) (m3 p base-m3 numX d) (m4 p base-m4 numX d) knots)
    as [a [b [c [f g]]]].
  clear knots. unfold ClockAlgebra.m0,ClockAlgebra.m1,ClockAlgebra.m2,ClockAlgebra.m3,ClockAlgebra.m4,base,numX in *.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd] in *.
  assert (r:1324473818080*qa p=qa d*1117906717836720) by lra.
  assert (s:1324473818080*qb p=qa d*938082390840) by lra.
  assert (u:1324473818080*qc p=qa d*220085019) by lra.
  assert (v:1324473818080*qb d=qa d*(-620267928)) by lra.
  assert (w:1324473818080*qc d=qa d*(-988036)) by lra.
  split;intro t;unfold ClockAlgebra.val;
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  - pose proof (f_equal (fun z=>z*t) s). pose proof (f_equal (fun z=>z*t*t) u). lra.
  - pose proof (f_equal (fun z=>z*t) v). pose proof (f_equal (fun z=>z*t*t) w). lra.
Qed.

Definition Legal (d:Q) := forall t:K,0<=t -> t<=1 -> 0<val d t.

Theorem base_law : Legal base.
Proof.
  intros t a b. unfold base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. nra.
Qed.

Theorem constant_law (d:Q) (p:Legal d) : 0<qa d.
Proof. pose proof (p 0 (Rle_refl _) Rle_0_1). unfold ClockAlgebra.val in H. lra. Qed.

Theorem recover_law (p q d:Q) (hx:Five (cross p numX d))
    (hy:Three (fun t=>qa base*val q t-qa d*val numY t)) : Identical p q d.
Proof.
  destruct (joint_law _ _ hx) as [x den].
  set (r:=mix (qa base) (qa d) q numY).
  assert (eq:forall t:K,p2 (qa r) (qb r) (qc r) t = qa base*val q t-qa d*val numY t).
  { intro t. rewrite <-(mix_law R 0 1 Rplus Rmult Rminus Ropp RTheory).
    fold r. unfold ClockAlgebra.p2,ClockAlgebra.p1,ClockAlgebra.val. ring. }
  destruct hy as [u [v [w [uv [vw [h1 [h2 h3]]]]]]].
  destruct (quadratic_law (qa r) (qb r) (qc r) _ _ _ uv vw
    (eq_trans (eq u) h1) (eq_trans (eq v) h2) (eq_trans (eq w) h3)) as [a [b c]].
  intro t. split. exact (x t). split.
  - pose proof (eq t) as et. rewrite a,b,c in et. unfold ClockAlgebra.p2,ClockAlgebra.p1 in et. lra.
  - exact (den t).
Qed.

Theorem motion_law (p q d:Q) (h:Legal d) (same:Identical p q d)
    (t:K) (lo:0<=t) (hi:t<=1) :
    ratio p d t=ratio numX base t /\ ratio q d t=ratio numY base t.
Proof.
  destruct (same t) as [x [y z]].
  assert (normal:forall a b:Q,qa base*val a t=qa d*val b t -> ratio a d t=ratio b base t).
  { intros a b m. unfold ratio.
    pose proof (constant_law _ base_law) as nz.
    pose proof (h t lo hi). pose proof (base_law t lo hi).
    assert (prod:qa base*(val a t*val base t-val b t*val d t)=0).
    { replace (qa base*(val a t*val base t-val b t*val d t))
       with ((qa base*val a t)*val base t-val b t*(qa base*val d t)) by ring.
      rewrite m,z. ring. }
    destruct (Rmult_integral _ _ prod) as [bad|eq]. lra.
    apply Rmult_eq_reg_r with (r:=val d t*val base t).
    - replace (val a t/val d t*(val d t*val base t)) with (val a t*val base t) by (field;lra).
      replace (val b t/val base t*(val d t*val base t)) with (val b t*val d t) by (field;lra). lra.
    - nra. }
  exact (conj (normal _ _ x) (normal _ _ y)).
Qed.
