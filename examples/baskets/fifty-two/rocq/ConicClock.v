From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm.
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

Definition stride (p d : Q) (s t : K) :=
  val p t*val d s - val p s*val d t.

Definition surface (p q d : Q) (x y : K) :=
  equation (perp q d) (perp d p) (perp p q) x y 1.

Definition outline (p q d : Q) :=
  partDisc (perp q d) (perp d p).

Definition regular (p q d : Q) :=
  fullDet (perp q d) (perp d p) (perp p q).

Definition Rising (p d:Q) := forall s t:K,0<=s -> s<t -> t<=1 -> 0<stride p d s t.
Definition Allowed (p q d:Q) := Legal d /\ Rising p d /\ Rising q d.
Definition Drawn (p q d:Q) :=
  regular p q d <> 0 /\ forall t:K,0<=t -> t<=1 -> surface p q d (ratio p d t) (ratio q d t)=0.
Definition Hyper (p q d:Q) := Drawn p q d /\ 0<outline p q d.
Definition Oval (p q d:Q) := Drawn p q d /\ outline p q d<0.

Theorem drawing_law (p q d:Q) (h:Legal d) (v:volume p q d<>0) : Drawn p q d.
Proof.
  split.
  - unfold regular. rewrite (determinant_law R 0 1 Rplus Rmult Rminus Ropp RTheory),
      (cofactor_law R 0 1 Rplus Rmult Rminus Ropp RTheory).
    pose proof (Rmult_integral_contrapositive _ _ (conj v v)) as z.
    pose proof (Rmult_integral_contrapositive _ _ (conj z z)). lra.
  - intros t lo hi. pose proof (h t lo hi) as nt.
    apply Rmult_eq_reg_r with (r:=val d t);[|lra].
    apply Rmult_eq_reg_r with (r:=val d t);[|lra].
    unfold surface,ratio.
    rewrite <- (scaling_law R 0 1 Rplus Rmult Rminus Ropp RTheory).
    replace (val p t/val d t*val d t) with (val p t) by (field;lra).
    replace (val q t/val d t*val d t) with (val q t) by (field;lra).
    rewrite Rmult_1_l,(image_law R 0 1 Rplus Rmult Rminus Ropp RTheory). ring.
Qed.

Theorem outline_law (p q d:Q) : outline p q d=volume p q d*volume p q d*area d.
Proof.
  unfold outline. rewrite (infinity_law R 0 1 Rplus Rmult Rminus Ropp RTheory),
    (scale_law R 0 1 Rplus Rmult Rminus Ropp RTheory). reflexivity.
Qed.

Theorem side_law (d:Q) (a:0<qa d) (b:val d 2000<0) : 0<area d.
Proof.
  assert (t:qa d*val d 2000<0) by nra.
  pose proof (Rle_0_sqr (qa d+1000*qb d)) as u.
  unfold Rsqr in u. unfold ClockAlgebra.val in t. unfold ImageForm.area. nra.
Qed.

Theorem span_law (p q d:Q) (h:Rising p d) (l:chord p q d 0<0)
    (m:0<chord p q d (1/2)) (r:chord p q d 1<0) : volume p q d<>0.
Proof.
  assert (a:stride p d 0 (1/2)*chord p q d 1<0) by
    (pose proof (h 0 (1/2) (ltac:(lra)) (ltac:(lra)) (ltac:(lra)));nra).
  assert (b:stride p d (1/2) 1*chord p q d 0<0) by
    (pose proof (h (1/2) 1 (ltac:(lra)) (ltac:(lra)) (ltac:(lra)));nra).
  assert (c:0<stride p d 0 1*chord p q d (1/2)) by
    (apply Rmult_lt_0_compat;[apply h;lra|exact m]).
  intros z.
  assert (e:stride p d 0 (1/2)*chord p q d 1+stride p d (1/2) 1*chord p q d 0-
      stride p d 0 1*chord p q d (1/2)=25000*volume p q d).
  { unfold stride,chord,ClockAlgebra.val,ImageForm.volume,ImageForm.inner3,ImageForm.perp,
      ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. field. }
  rewrite z in e. lra.
Qed.

Theorem fit_law (p q d:Q) (ok:Allowed p q d) (l:chord p q d 0<0)
    (m:0<chord p q d (1/2)) (r:chord p q d 1<0) (b:val d 2000<0) : Hyper p q d.
Proof.
  destruct ok as [pos [rise _]].
  pose proof (span_law _ _ _ rise l m r) as v.
  split. exact (drawing_law _ _ _ pos v). rewrite outline_law. apply Rmult_lt_0_compat.
  - nra.
  - apply side_law. pose proof (pos 0 (ltac:(lra)) (ltac:(lra))) as h. unfold ClockAlgebra.val in h. lra. exact b.
Qed.
