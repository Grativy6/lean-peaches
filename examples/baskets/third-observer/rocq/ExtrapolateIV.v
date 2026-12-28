From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation mkQ := (ClockAlgebra.mkQ R).
Local Abbreviation qa := (ClockAlgebra.qa R).
Local Abbreviation qb := (ClockAlgebra.qb R).
Local Abbreviation qc := (ClockAlgebra.qc R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).
Local Abbreviation cast := IZR.

Local Abbreviation perp := (ImageForm.perp R Rmult Rminus).
Local Abbreviation volume := (ImageForm.volume R Rplus Rmult Rminus).
Local Abbreviation area := (ImageForm.area R Rplus Rmult Rminus).
Local Abbreviation slopeGap := (ImageForm.slopeGap R Rplus Rmult Rminus).



Theorem box40_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 9 372845833787)
    (h3 : Cell p d 15 644368969685)
    (h4 : Cell p d 19 825286952576) :
    Frame d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct h3 as [l3 r3].
  destruct h4 as [l4 r4].
  unfold Frame.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
Qed.

Theorem box41_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 9 372845833787)
    (h3 : Cell p d 15 644368969685)
    (h4 : Cell p d 21 915716732076) :
    Frame d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct h3 as [l3 r3].
  destruct h4 as [l4 r4].
  unfold Frame.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
Qed.

Theorem box42_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 9 372845833787)
    (h3 : Cell p d 17 734837700707)
    (h4 : Cell p d 21 915716732076) :
    Frame d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct h3 as [l3 r3].
  destruct h4 as [l4 r4].
  unfold Frame.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
Qed.

Theorem box43_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 9 372845833787)
    (h3 : Cell p d 19 825286952576)
    (h4 : Cell p d 21 915716732076) :
    Frame d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct h3 as [l3 r3].
  destruct h4 as [l4 r4].
  unfold Frame.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
Qed.

Theorem box44_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 11 463373043019)
    (h3 : Cell p d 15 644368969685)
    (h4 : Cell p d 21 915716732076) :
    Frame d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct h3 as [l3 r3].
  destruct h4 as [l4 r4].
  unfold Frame.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
Qed.

Theorem box45_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 11 463373043019)
    (h3 : Cell p d 17 734837700707)
    (h4 : Cell p d 21 915716732076) :
    Frame d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct h3 as [l3 r3].
  destruct h4 as [l4 r4].
  unfold Frame.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
Qed.

Theorem box46_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 11 463373043019)
    (h3 : Cell p d 19 825286952576)
    (h4 : Cell p d 21 915716732076) :
    Frame d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct h3 as [l3 r3].
  destruct h4 as [l4 r4].
  unfold Frame.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
Qed.

Theorem box47_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 13 553880752719)
    (h3 : Cell p d 15 644368969685)
    (h4 : Cell p d 19 825286952576) :
    Frame d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct h3 as [l3 r3].
  destruct h4 as [l4 r4].
  unfold Frame.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
Qed.

Theorem box48_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 13 553880752719)
    (h3 : Cell p d 15 644368969685)
    (h4 : Cell p d 21 915716732076) :
    Frame d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct h3 as [l3 r3].
  destruct h4 as [l4 r4].
  unfold Frame.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
Qed.

Theorem box49_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 13 553880752719)
    (h3 : Cell p d 17 734837700707)
    (h4 : Cell p d 21 915716732076) :
    Frame d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct h3 as [l3 r3].
  destruct h4 as [l4 r4].
  unfold Frame.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
Qed.

Theorem box50_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 13 553880752719)
    (h3 : Cell p d 19 825286952576)
    (h4 : Cell p d 21 915716732076) :
    Frame d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct h3 as [l3 r3].
  destruct h4 as [l4 r4].
  unfold Frame.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
Qed.

Theorem box51_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 7 282299118225)
    (h2 : Cell p d 13 553880752719)
    (h3 : Cell p d 15 644368969685)
    (h4 : Cell p d 21 915716732076) :
    Frame d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct h3 as [l3 r3].
  destruct h4 as [l4 r4].
  unfold Frame.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
Qed.

Theorem box52_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 7 282299118225)
    (h2 : Cell p d 13 553880752719)
    (h3 : Cell p d 19 825286952576)
    (h4 : Cell p d 21 915716732076) :
    Frame d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct h3 as [l3 r3].
  destruct h4 as [l4 r4].
  unfold Frame.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h l0 r1 l2 r3 l4. lra.
  - clear -h r0 l1 r2 l3 r4. lra.
Qed.
