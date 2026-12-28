From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings.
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

Definition probe (p d : Q) (w i : K) :=
  swing 10 p d w (i / 2000000000).

Definition chord (p q d : Q) (t : K) :=
  100000*val q t - 40903*val p t - 36372*val d t.

Theorem left_law (p q d : Q) (h : 0 < qa d)
    (s0 : 0 <= probe p d 1 21083750)
    (s1 : probe p d 9 745691650 <= 0)
    (s2 : 0 <= probe p d 15 1288737950)
    (s3 : probe p d 21 1831433450 <= 0)
    (s4 : probe q d 9 312700748 <= 0)
    (s5 : 0 <= probe q d 11 755279190)
    (s6 : probe q d 13 1197832730 <= 0)
    (s7 : 0 <= probe q d 15 1640361370) :
    chord p q d 0 < 0.
Proof. unfold probe,swing,chord,ClockAlgebra.val in *. lra. Qed.

Theorem center_law (p q d : Q) (h : 0 < qa d)
    (s0 : 0 <= probe p d 1 21083750)
    (s1 : probe p d 9 745691650 <= 0)
    (s2 : 0 <= probe p d 15 1288737950)
    (s3 : probe p d 21 1831433450 <= 0)
    (s4 : probe q d 9 312700748 <= 0)
    (s5 : 0 <= probe q d 11 755279190)
    (s6 : probe q d 13 1197832730 <= 0)
    (s7 : 0 <= probe q d 15 1640361370) :
    0 < chord p q d (1/2).
Proof. unfold probe,swing,chord,ClockAlgebra.val in *. lra. Qed.

Theorem right_law (p q d : Q) (h : 0 < qa d)
    (s0 : 0 <= probe p d 1 21083750)
    (s1 : probe p d 9 745691650 <= 0)
    (s2 : 0 <= probe p d 15 1288737950)
    (s3 : 0 <= probe p d 21 1831433470)
    (s4 : probe q d 9 312700748 <= 0)
    (s5 : 0 <= probe q d 11 755279190)
    (s6 : probe q d 13 1197832730 <= 0)
    (s7 : probe q d 15 1640361350 <= 0) :
    chord p q d 1 < 0.
Proof. unfold probe,swing,chord,ClockAlgebra.val in *. lra. Qed.

Theorem far_law (p q d : Q) (h : 0 < qa d)
    (s0 : probe p d 1 21083729 <= 0)
    (s1 : 0 <= probe p d 9 745691670)
    (s2 : probe p d 15 1288737930 <= 0)
    (s3 : 0 <= probe p d 21 1831433470)
    (s4 : probe q d 9 312700748 <= 0)
    (s5 : 0 <= probe q d 11 755279190)
    (s6 : probe q d 13 1197832730 <= 0)
    (s7 : 0 <= probe q d 15 1640361370) :
    val d 2000 < 0.
Proof. unfold probe,swing,ClockAlgebra.val in *. lra. Qed.
