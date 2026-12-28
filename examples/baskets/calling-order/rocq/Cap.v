From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm.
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

Local Abbreviation cast := IZR.

Local Abbreviation perp := (ImageForm.perp R Rmult Rminus).
Local Abbreviation volume := (ImageForm.volume R Rplus Rmult Rminus).
Local Abbreviation area := (ImageForm.area R Rplus Rmult Rminus).
Local Abbreviation pairing := (ImageForm.pairing R Rplus Rmult Rminus).
Local Abbreviation equation := (ImageForm.equation R Rplus Rmult Rminus).
Local Abbreviation fullDet := (ImageForm.fullDet R Rplus Rmult Rminus).
Local Abbreviation partDisc := (ImageForm.partDisc R Rplus Rmult Rminus).
Local Abbreviation slopeGap := (ImageForm.slopeGap R Rplus Rmult Rminus).

Local Abbreviation bow := (BowForm.bow R Rplus Rmult Rminus).
Local Abbreviation signed := (BowForm.signed R Rplus Rmult Rminus).
Local Abbreviation row3 := (BowForm.row3 R Rplus Rmult).
Local Abbreviation dist := (BowForm.dist R Rmult Rminus).

Definition guide (w : K) :=
  bow 36363880 2047489 98 w.

Definition height (q d : Q) (t : K) :=
  100000000*ratio q d t.

Definition Close (w z:K) := guide w-190<z /\ z<guide w+190.
Definition Mark (p q d:Q) (w:K) := exists t:K,0<=t /\ t<=1 /\ wave 10 p d t=w /\ Close w (height q d t).

Theorem bend_law (a b c r s t:K) (u:a+2<=b) (v:b+2<=c)
    (x:Close a r) (y:Close b s) (z:Close c t) : signed a b c r s t<0.
Proof.
  pose proof (Rmult_lt_compat_l (b-a) _ _ (ltac:(lra)) (proj2 z)) as p.
  pose proof (Rmult_lt_compat_l (c-b) _ _ (ltac:(lra)) (proj2 x)) as q.
  pose proof (Rmult_lt_compat_l (c-a) _ _ (ltac:(lra)) (proj1 y)) as h.
  assert (f:4<=(b-a)*(c-b)) by nra.
  pose proof (Rmult_le_compat_r (c-a) _ _ (ltac:(lra)) f) as e.
  assert (w:signed a b c (guide a+190) (guide b-190) (guide c+190)<0).
  { rewrite (margin_law R 0 1 Rplus Rmult Rminus Ropp RTheory). unfold guide.
    rewrite (bow_law R 0 1 Rplus Rmult Rminus Ropp RTheory). unfold BowForm.dist. lra. }
  unfold BowForm.signed in *. lra.
Qed.

Theorem project_law (p q d:Q) (t:K) (h:0<val d t) :
    row3 p q d t=mkQ (ratio p d t*val d t) (ratio q d t*val d t) (val d t).
Proof.
  unfold ratio,BowForm.row3.
  replace (val p t/val d t*val d t) with (val p t) by (field;lra).
  replace (val q t/val d t*val d t) with (val q t) by (field;lra). reflexivity.
Qed.

Theorem shape_law (p q d:Q) (ok:Allowed p q d) (a b c:K)
    (u:a+2<=b) (v:b+2<=c) (x:Mark p q d a) (y:Mark p q d b) (z:Mark p q d c) :
    volume p q d<>0.
Proof.
  destruct x as [i [lo [hi [p1 m1]]]].
  destruct y as [j [lo' [hi' [p2 m2]]]].
  destruct z as [k [lo'' [hi'' [p3 m3]]]].
  pose proof (bend_law _ _ _ _ _ _ u v m1 m2 m3) as h.
  intros zero. pose proof (proj1 ok i lo hi) as l. pose proof (proj1 ok j lo' hi') as r.
  pose proof (proj1 ok k lo'' hi'') as s.
  pose proof (van_law R 0 1 Rplus Rmult Rminus Ropp RTheory p q d i j k) as w.
  rewrite (Cap.project_law p q d i l),(Cap.project_law p q d j r),(Cap.project_law p q d k s),
    (BowForm.project_law R 0 1 Rplus Rmult Rminus Ropp RTheory),zero,Rmult_0_r in w.
  destruct (Rmult_integral _ _ w) as [w1|w1];[|lra].
  destruct (Rmult_integral _ _ w1) as [w2|w2];[|lra].
  destruct (Rmult_integral _ _ w2) as [g|g];[|lra].
  rewrite <-p1,<-p2,<-p3 in h. unfold wave,height in h.
  rewrite (rescale_law R 0 1 Rplus Rmult Rminus Ropp RTheory),g in h. lra.
Qed.

Theorem move_law (q d:Q) (leg:Legal d) (rise:Rising q d) (s t:K)
    (lo:0<=s) (g:s<=t) (hi:t<=1) : height q d s<=height q d t.
Proof.
  destruct (Req_dec s t) as [e|e]. subst. lra.
  pose proof (leg s lo (ltac:(lra))) as x. pose proof (leg t (ltac:(lra)) hi) as y.
  pose proof (rise s t lo (ltac:(lra)) hi) as j. unfold stride in j.
  assert (a:ratio q d s < ratio q d t).
  { unfold ratio. apply (Rmult_lt_reg_r (val d s*val d t)). nra.
    replace (val q s/val d s*(val d s*val d t)) with (val q s*val d t) by (field;lra).
    replace (val q t/val d t*(val d s*val d t)) with (val q t*val d s) by (field;lra). lra. }
  unfold height. lra.
Qed.

Definition Band (q d:Q) (w l u:K) :=
  (guide w-190)*val d (l/2000000000)<100000000*val q (l/2000000000) /\
  100000000*val q (u/2000000000)<(guide w+190)*val d (u/2000000000).

Theorem transfer_law (n:nat) (g:(8<=n)%nat) (p q d:Q) (ok:Allowed p q d)
    (w l u f:K) (j:Z) (info:Guide originX w l u f j)
    (band:Band q d w l u) (read:Agrees n originX p d w) : Mark p q d w.
Proof.
  destruct info as [A [B [C [D [E [F [G [H [I J]]]]]]]]].
  destruct read as [a [b [ha [[r [s y]] h]]]].
  destruct (bound_law originX base base_law (proj1 (proj2 parent_law)) w (f/2000000000)
    ((f+1)/2000000000) a ha (ltac:(lra)) (ltac:(lra)) I (ltac:(lra)) J) as [r1 r2].
  destruct (TimeBoxes.clock_law n g a b f l u j C D E F G H (ltac:(lra)) (ltac:(lra)) h) as [lo hi].
  destruct ok as [leg [_ yq]].
  exists b. split. exact r. split. exact s. split.
  - exact (proj1 (proj2 (proj2 (sign_law 10 p d _ _ leg r s))) y).
  - destruct band as [left right]. split.
    + refine (Rlt_le_trans _ _ _ _ (move_law q d leg yq (l/2000000000) b (ltac:(lra)) (ltac:(lra)) s)).
      set (t:=l/2000000000). pose proof (leg t (ltac:(unfold t;lra)) (ltac:(unfold t;lra))) as k.
      apply (Rmult_lt_reg_r (val d t)). exact k. unfold height,ratio.
      replace (100000000*(val q t/val d t)*val d t) with (100000000*val q t) by (field;lra).
      exact left.
    + refine (Rle_lt_trans _ _ _ (move_law q d leg yq b (u/2000000000) r (ltac:(lra)) (ltac:(lra))) _).
      set (t:=u/2000000000). pose proof (leg t (ltac:(unfold t;lra)) (ltac:(unfold t;lra))) as k.
      apply (Rmult_lt_reg_r (val d t)). exact k. unfold height,ratio.
      replace (100000000*(val q t/val d t)*val d t) with (100000000*val q t) by (field;lra).
      exact right.
Qed.
