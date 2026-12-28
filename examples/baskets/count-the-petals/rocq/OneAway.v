From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents FineWindows.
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



Theorem distant_law (p d : Q) (h : 0<qa d)
    (s0 : Bin p d 1 210837310170 210837310190)
    (s1 : Bin p d 5 3834657790589 3834657790610)
    (s2 : Bin p d 9 7456916675730 7456916675750)
    (s3 : Bin p d 15 12887379393688 12887379393710)
    (s4 : Bin p d 21 18314334641510 18314334641532) :
    val d 2000<0.
Proof.
  destruct s0 as [_ a]. destruct s1 as [b _]. destruct s2 as [_ c]. destruct s3 as [e _]. destruct s4 as [_ f].
  unfold point,swing,ClockAlgebra.val in *. lra.
Qed.

Theorem loss1_law (p q d : Q) (ok : Allowed p q d)
    (s0 : Bin p d 1 210837310170 210837310190)
    (s1 : Bin p d 5 3834657790589 3834657790610)
    (s2 : Bin p d 9 7456916675730 7456916675750)
    (s3 : Bin p d 15 12887379393688 12887379393710)
    (s4 : Bin p d 21 18314334641510 18314334641532)
    (s6 : Bin q d 11 7552791711550 7552791711570)
    (s7 : Bin q d 13 11978327434828 11978327434850)
    (s8 : Bin q d 15 16403613666350 16403613666370) :
    Hyper p q d.
Proof.
  assert (h:0<qa d) by (pose proof (proj1 ok 0 (ltac:(lra)) (ltac:(lra))) as z;unfold ClockAlgebra.val in z;lra).
  pose proof (distant_law p d h s0 s1 s2 s3 s4) as far.
  apply (fit_law p q d ok).
  - pose proof (proj2 s0) as t0. pose proof (proj1 s1) as t1. pose proof (proj2 s2) as t2. pose proof (proj1 s3) as t3. pose proof (proj2 s4) as t4. pose proof (proj1 s6) as t6. pose proof (proj2 s7) as t7. pose proof (proj1 s8) as t8.
    unfold point,swing,chord,ClockAlgebra.val in *. lra.
  - pose proof (proj2 s0) as t0. pose proof (proj1 s1) as t1. pose proof (proj2 s2) as t2. pose proof (proj1 s3) as t3. pose proof (proj2 s4) as t4. pose proof (proj2 s6) as t6. pose proof (proj2 s7) as t7. pose proof (proj1 s8) as t8.
    unfold point,swing,chord,ClockAlgebra.val in *. lra.
  - pose proof (proj2 s0) as t0. pose proof (proj1 s1) as t1. pose proof (proj2 s2) as t2. pose proof (proj1 s3) as t3. pose proof (proj2 s4) as t4. pose proof (proj1 s6) as t6. pose proof (proj2 s7) as t7. pose proof (proj1 s8) as t8.
    unfold point,swing,chord,ClockAlgebra.val in *. lra.
  - exact far.
Qed.

Theorem loss2_law (p q d : Q) (ok : Allowed p q d)
    (s0 : Bin p d 1 210837310170 210837310190)
    (s1 : Bin p d 5 3834657790589 3834657790610)
    (s2 : Bin p d 9 7456916675730 7456916675750)
    (s3 : Bin p d 15 12887379393688 12887379393710)
    (s4 : Bin p d 21 18314334641510 18314334641532)
    (s5 : Bin q d 9 3127007502170 3127007502190)
    (s7 : Bin q d 13 11978327434828 11978327434850)
    (s8 : Bin q d 15 16403613666350 16403613666370) :
    Hyper p q d.
Proof.
  assert (h:0<qa d) by (pose proof (proj1 ok 0 (ltac:(lra)) (ltac:(lra))) as z;unfold ClockAlgebra.val in z;lra).
  pose proof (distant_law p d h s0 s1 s2 s3 s4) as far.
  apply (fit_law p q d ok).
  - pose proof (proj2 s0) as t0. pose proof (proj1 s1) as t1. pose proof (proj2 s2) as t2. pose proof (proj1 s3) as t3. pose proof (proj2 s4) as t4. pose proof (proj1 s5) as t5. pose proof (proj2 s7) as t7. pose proof (proj1 s8) as t8.
    unfold point,swing,chord,ClockAlgebra.val in *. lra.
  - pose proof (proj2 s0) as t0. pose proof (proj1 s1) as t1. pose proof (proj2 s2) as t2. pose proof (proj1 s3) as t3. pose proof (proj2 s4) as t4. pose proof (proj2 s5) as t5. pose proof (proj2 s7) as t7. pose proof (proj1 s8) as t8.
    unfold point,swing,chord,ClockAlgebra.val in *. lra.
  - pose proof (proj2 s0) as t0. pose proof (proj1 s1) as t1. pose proof (proj2 s2) as t2. pose proof (proj1 s3) as t3. pose proof (proj2 s4) as t4. pose proof (proj1 s5) as t5. pose proof (proj2 s7) as t7. pose proof (proj1 s8) as t8.
    unfold point,swing,chord,ClockAlgebra.val in *. lra.
  - exact far.
Qed.

Theorem loss3_law (p q d : Q) (ok : Allowed p q d)
    (s0 : Bin p d 1 210837310170 210837310190)
    (s1 : Bin p d 5 3834657790589 3834657790610)
    (s2 : Bin p d 9 7456916675730 7456916675750)
    (s3 : Bin p d 15 12887379393688 12887379393710)
    (s4 : Bin p d 21 18314334641510 18314334641532)
    (s5 : Bin q d 9 3127007502170 3127007502190)
    (s6 : Bin q d 11 7552791711550 7552791711570)
    (s8 : Bin q d 15 16403613666350 16403613666370) :
    Hyper p q d.
Proof.
  assert (h:0<qa d) by (pose proof (proj1 ok 0 (ltac:(lra)) (ltac:(lra))) as z;unfold ClockAlgebra.val in z;lra).
  pose proof (distant_law p d h s0 s1 s2 s3 s4) as far.
  apply (fit_law p q d ok).
  - pose proof (proj2 s0) as t0. pose proof (proj1 s1) as t1. pose proof (proj2 s2) as t2. pose proof (proj1 s3) as t3. pose proof (proj2 s4) as t4. pose proof (proj1 s5) as t5. pose proof (proj2 s6) as t6. pose proof (proj1 s8) as t8.
    unfold point,swing,chord,ClockAlgebra.val in *. lra.
  - pose proof (proj2 s0) as t0. pose proof (proj1 s1) as t1. pose proof (proj2 s2) as t2. pose proof (proj1 s3) as t3. pose proof (proj2 s4) as t4. pose proof (proj1 s5) as t5. pose proof (proj2 s6) as t6. pose proof (proj2 s8) as t8.
    unfold point,swing,chord,ClockAlgebra.val in *. lra.
  - pose proof (proj2 s0) as t0. pose proof (proj1 s1) as t1. pose proof (proj2 s2) as t2. pose proof (proj1 s3) as t3. pose proof (proj2 s4) as t4. pose proof (proj1 s5) as t5. pose proof (proj2 s6) as t6. pose proof (proj1 s8) as t8.
    unfold point,swing,chord,ClockAlgebra.val in *. lra.
  - exact far.
Qed.

Theorem loss4_law (p q d : Q) (ok : Allowed p q d)
    (s0 : Bin p d 1 210837310170 210837310190)
    (s1 : Bin p d 5 3834657790589 3834657790610)
    (s2 : Bin p d 9 7456916675730 7456916675750)
    (s3 : Bin p d 15 12887379393688 12887379393710)
    (s4 : Bin p d 21 18314334641510 18314334641532)
    (s5 : Bin q d 9 3127007502170 3127007502190)
    (s6 : Bin q d 11 7552791711550 7552791711570)
    (s7 : Bin q d 13 11978327434828 11978327434850) :
    Hyper p q d.
Proof.
  assert (h:0<qa d) by (pose proof (proj1 ok 0 (ltac:(lra)) (ltac:(lra))) as z;unfold ClockAlgebra.val in z;lra).
  pose proof (distant_law p d h s0 s1 s2 s3 s4) as far.
  apply (fit_law p q d ok).
  - pose proof (proj2 s0) as t0. pose proof (proj1 s1) as t1. pose proof (proj2 s2) as t2. pose proof (proj1 s3) as t3. pose proof (proj2 s4) as t4. pose proof (proj1 s5) as t5. pose proof (proj2 s6) as t6. pose proof (proj1 s7) as t7.
    unfold point,swing,chord,ClockAlgebra.val in *. lra.
  - pose proof (proj2 s0) as t0. pose proof (proj1 s1) as t1. pose proof (proj2 s2) as t2. pose proof (proj1 s3) as t3. pose proof (proj2 s4) as t4. pose proof (proj1 s5) as t5. pose proof (proj2 s6) as t6. pose proof (proj2 s7) as t7.
    unfold point,swing,chord,ClockAlgebra.val in *. lra.
  - pose proof (proj1 s0) as t0. pose proof (proj2 s1) as t1. pose proof (proj1 s2) as t2. pose proof (proj2 s3) as t3. pose proof (proj1 s4) as t4. pose proof (proj1 s5) as t5. pose proof (proj2 s6) as t6. pose proof (proj1 s7) as t7.
    unfold point,swing,chord,ClockAlgebra.val in *. lra.
  - exact far.
Qed.
