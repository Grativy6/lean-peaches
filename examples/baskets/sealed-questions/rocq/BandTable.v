From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap.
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



Definition Windows (q d:Q) :=
  Box q d 9 312700748 312700770 /\
  Box q d 11 755279169 755279190 /\
  Box q d 13 1197832730 1197832750 /\
  Box q d 15 1640361350 1640361370.

Theorem anchors_law :
  Guide originX 1 21083729 21083750 21083731 1054187%Z /\
  Guide originX 3 202294270 202294290 202294281 10114714%Z /\
  Guide originX 5 383465770 383465790 383465779 19173289%Z /\
  Guide originX 7 564598230 564598250 564598236 28229912%Z /\
  Guide originX 9 745691650 745691670 745691667 37284583%Z /\
  Guide originX 11 926746070 926746090 926746086 46337304%Z /\
  Guide originX 13 1107761490 1107761510 1107761505 55388075%Z /\
  Guide originX 15 1288737930 1288737950 1288737939 64436897%Z /\
  Guide originX 17 1469675390 1469675410 1469675401 73483770%Z /\
  Guide originX 19 1650573890 1650573910 1650573905 82528695%Z /\
  Guide originX 21 1831433450 1831433470 1831433464 91571673%Z.
Proof.
  unfold Guide,probe,swing,originX,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra.
Qed.

Theorem bounds_law (q d:Q) (h:Legal d) (win:Windows q d) :
  Band q d 1 21083729 21083750 /\
  Band q d 3 202294270 202294290 /\
  Band q d 5 383465770 383465790 /\
  Band q d 7 564598230 564598250 /\
  Band q d 9 745691650 745691670 /\
  Band q d 11 926746070 926746090 /\
  Band q d 13 1107761490 1107761510 /\
  Band q d 15 1288737930 1288737950 /\
  Band q d 17 1469675390 1469675410 /\
  Band q d 19 1650573890 1650573910 /\
  Band q d 21 1831433450 1831433470.
Proof.
  destruct win as [[a b] [[c e] [[f g] [i j]]]].
  assert (x:0<qa d) by (pose proof (h 0 (ltac:(lra)) (ltac:(lra))) as z;unfold ClockAlgebra.val in z;lra).
  pose proof (h 1 (ltac:(lra)) (ltac:(lra))) as y.
  unfold Band,guide,BowForm.bow. unfold probe,swing,ClockAlgebra.val in *.
  repeat split;lra.
Qed.

Theorem pass_law (n:nat) (h:(8<=n)%nat) (p q d:Q) (ok:Allowed p q d)
    (win:Windows q d) (w:K) (legal:XWall w) (read:Agrees n originX p d w) : Mark p q d w.
Proof.
  destruct anchors_law as [l1 [l3 [l5 [l7 [l9 [l11 [l13 [l15 [l17 [l19 l21]]]]]]]]]].
  destruct (bounds_law q d (proj1 ok) win) as [u1 [u3 [u5 [u7 [u9 [u11 [u13 [u15 [u17 [u19 u21]]]]]]]]]].
  destruct legal as [k|[k|[k|[k|[k|[k|[k|[k|[k|[k|k]]]]]]]]]];subst w.
  - exact (transfer_law n h p q d ok _ _ _ _ _ l1 u1 read).
  - exact (transfer_law n h p q d ok _ _ _ _ _ l3 u3 read).
  - exact (transfer_law n h p q d ok _ _ _ _ _ l5 u5 read).
  - exact (transfer_law n h p q d ok _ _ _ _ _ l7 u7 read).
  - exact (transfer_law n h p q d ok _ _ _ _ _ l9 u9 read).
  - exact (transfer_law n h p q d ok _ _ _ _ _ l11 u11 read).
  - exact (transfer_law n h p q d ok _ _ _ _ _ l13 u13 read).
  - exact (transfer_law n h p q d ok _ _ _ _ _ l15 u15 read).
  - exact (transfer_law n h p q d ok _ _ _ _ _ l17 u17 read).
  - exact (transfer_law n h p q d ok _ _ _ _ _ l19 u19 read).
  - exact (transfer_law n h p q d ok _ _ _ _ _ l21 u21 read).
Qed.
