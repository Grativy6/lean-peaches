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



Theorem east1_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 1 10541865509)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 21 915716732076) :
    East p d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct box as [_ [b [c [u v]]]].
  unfold East.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split;lra.
Qed.

Theorem east2_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 1 10541865509)
    (h1 : Cell p d 3 101147140894)
    (h2 : Cell p d 21 915716732076) :
    East p d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct box as [_ [b [c [u v]]]].
  unfold East.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split;lra.
Qed.

Theorem east3_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 21 915716732076) :
    East p d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct box as [_ [b [c [u v]]]].
  unfold East.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split;lra.
Qed.

Theorem east4_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 1 10541865509)
    (h1 : Cell p d 15 644368969685)
    (h2 : Cell p d 19 825286952576) :
    East p d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct box as [_ [b [c [u v]]]].
  unfold East.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split;lra.
Qed.

Theorem east5_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 1 10541865509)
    (h1 : Cell p d 7 282299118225)
    (h2 : Cell p d 21 915716732076) :
    East p d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct box as [_ [b [c [u v]]]].
  unfold East.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split;lra.
Qed.

Theorem east6_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 1 10541865509)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 9 372845833787) :
    East p d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct box as [_ [b [c [u v]]]].
  unfold East.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split;lra.
Qed.

Theorem east7_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 15 644368969685) :
    East p d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct box as [_ [b [c [u v]]]].
  unfold East.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split;lra.
Qed.

Theorem east8_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 7 282299118225)
    (h2 : Cell p d 13 553880752719) :
    East p d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct box as [_ [b [c [u v]]]].
  unfold East.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split;lra.
Qed.

Theorem east9_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 1 10541865509)
    (h1 : Cell p d 9 372845833787)
    (h2 : Cell p d 13 553880752719) :
    East p d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct box as [_ [b [c [u v]]]].
  unfold East.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split;lra.
Qed.

Theorem north1_law (q d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell q d 11 377639585578)
    (h1 : Cell q d 13 598916371742)
    (h2 : Cell q d 15 820180683318) :
    North q d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct box as [_ [b [c [u v]]]].
  unfold North.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split;lra.
Qed.

Theorem north2_law (q d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell q d 9 156350375109)
    (h1 : Cell q d 13 598916371742)
    (h2 : Cell q d 15 820180683318) :
    North q d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct box as [_ [b [c [u v]]]].
  unfold North.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split;lra.
Qed.

Theorem north3_law (q d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell q d 9 156350375109)
    (h1 : Cell q d 11 377639585578)
    (h2 : Cell q d 15 820180683318) :
    North q d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct box as [_ [b [c [u v]]]].
  unfold North.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split;lra.
Qed.

Theorem north4_law (q d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell q d 9 156350375109)
    (h1 : Cell q d 11 377639585578)
    (h2 : Cell q d 13 598916371742) :
    North q d.
Proof.
  destruct h0 as [l0 r0].
  destruct h1 as [l1 r1].
  destruct h2 as [l2 r2].
  destruct box as [_ [b [c [u v]]]].
  unfold North.
  unfold swing,leftEnd,rightEnd,ClockAlgebra.val in *.
  repeat split;lra.
Qed.
