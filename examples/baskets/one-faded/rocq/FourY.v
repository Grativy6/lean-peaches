From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces.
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

Definition strip (q d : Q) (w t : K) :=
  2000000*val q t-(40903*w+727440)*val d t.

Definition slant (d : Q) :=
  11662748853839800000000000000000*qa d+87504833957299808567391808600000000*qb d+688291730838134320154544797907099800827*qc d.

Theorem squeeze_law (q d : Q)
    (l0 : probe q d 9 312700748 <= 0)
    (r1 : 0 <= probe q d 11 755279190)
    (l2 : probe q d 13 1197832730 <= 0)
    (r3 : 0 <= probe q d 15 1640361370) :
    slant d <= 0.
Proof. unfold probe,swing,slant,ClockAlgebra.val in *. lra. Qed.

Theorem first_law (q d : Q) (x : 0<qa d) (y : 0<val d 1)
    (l0 : probe q d 9 312700748 <= 0)
    (r1 : 0 <= probe q d 11 755279190)
    (l2 : probe q d 13 1197832730 <= 0)
    (r3 : 0 <= probe q d 15 1640361370) :
    strip q d 1 (21083750/2000000000) < 0.
Proof. unfold probe,swing,strip,ClockAlgebra.val in *. lra. Qed.

Theorem inside_law (q d : Q) (x : 0<qa d) (y : 0<val d 1)
    (r0 : 0 <= probe q d 9 312700770)
    (r1 : 0 <= probe q d 11 755279190)
    (l2 : probe q d 13 1197832730 <= 0)
    (r3 : 0 <= probe q d 15 1640361370) :
    0 < strip q d 9 (745691650/2000000000).
Proof. unfold probe,swing,strip,ClockAlgebra.val in *. lra. Qed.

Theorem last_law (q d : Q) (x : 0<qa d) (y : 0<val d 1)
    (r0 : 0 <= probe q d 9 312700770)
    (l1 : probe q d 11 755279169 <= 0)
    (r2 : 0 <= probe q d 13 1197832750)
    (l3 : probe q d 15 1640361350 <= 0) :
    strip q d 21 (1831433470/2000000000) < 0.
Proof. unfold probe,swing,strip,ClockAlgebra.val in *. lra. Qed.

Theorem positive_law (d:Q) (h:0<qa d) (z:slant d<=0) : 0<area d.
Proof.
  assert (p:qa d*slant d<=0) by nra.
  unfold slant in p.
  pose proof (Rle_0_sqr (688291730838134320154544797907099800827*qb d+175009667914599617134783617200000000*qa d)) as s.
  unfold Rsqr in s.
  assert (t:0<qa d*qa d) by nra. unfold ImageForm.area. lra.
Qed.

Theorem triple_law (p q d:Q) (a b c:K) :
    stride p d a b*chord p q d c+stride p d b c*chord p q d a-stride p d a c*chord p q d b =
      100000*(b-a)*(c-b)*(c-a)*volume p q d.
Proof.
  unfold stride,chord,ImageForm.volume,ImageForm.inner3,ImageForm.perp,ClockAlgebra.val,
    ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. ring.
Qed.

Theorem separate_law (p q d:Q) (h:Rising p d) (a b c:K) (h0:0<=a)
    (x:a<b) (y:b<c) (h1:c<=1) (l:chord p q d a<0)
    (m:0<chord p q d b) (r:chord p q d c<0) : volume p q d<>0.
Proof.
  assert (f:stride p d a b*chord p q d c<0) by (pose proof (h a b h0 x (ltac:(lra)));nra).
  assert (g:stride p d b c*chord p q d a<0) by (pose proof (h b c (ltac:(lra)) y h1);nra).
  assert (k:0<stride p d a c*chord p q d b) by (pose proof (h a c h0 (ltac:(lra)) h1);nra).
  intros z. pose proof (FourY.triple_law p q d a b c) as e. rewrite z in e. lra.
Qed.
