From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces FourY.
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



Definition Seven (n:nat) (p q d:Q) :=
  Agrees n originX p d 1 /\ Agrees n originX p d 9 /\ Agrees n originX p d 21 /\
  Agrees n originY q d 9 /\ Agrees n originY q d 11 /\ Agrees n originY q d 13 /\ Agrees n originY q d 15.

Theorem selection_law (n:nat) (p q d:Q) (z:AllEvents n p q d) : Seven n p q d.
Proof.
  destruct (proj1 z) as [i [j [_ [k s]]]]. exact (conj i (conj j (conj k s))).
Qed.

Theorem image_law (n:nat) (g:(8<=n)%nat) (p q d:Q) (ok:Allowed p q d)
    (keep:Seven n p q d) : Hyper p q d.
Proof.
  destruct guides_law as [z0 [z1 [_ [z3 [z4 [z5 [z6 z7]]]]]]].
  destruct keep as [x0 [x1 [x3 [x4 [x5 [x6 x7]]]]]].
  destruct ok as [leg [xp yp]]. destruct parent_law as [_ [xa ya]].
  assert (x:0<qa d) by (pose proof (leg 0 (ltac:(lra)) (ltac:(lra))) as z;unfold ClockAlgebra.val in z;lra).
  pose proof (leg 1 (ltac:(lra)) (ltac:(lra))) as y.
  pose proof (proj2 (box_law _ g _ _ _ xa leg xp _ _ _ _ _ z0 x0)) as h0.
  pose proof (proj1 (box_law _ g _ _ _ xa leg xp _ _ _ _ _ z1 x1)) as h1.
  pose proof (proj2 (box_law _ g _ _ _ xa leg xp _ _ _ _ _ z3 x3)) as h3.
  destruct (box_law _ g _ _ _ ya leg yp _ _ _ _ _ z4 x4) as [a1 a2].
  destruct (box_law _ g _ _ _ ya leg yp _ _ _ _ _ z5 x5) as [b1 b2].
  destruct (box_law _ g _ _ _ ya leg yp _ _ _ _ _ z6 x6) as [c1 c2].
  destruct (box_law _ g _ _ _ ya leg yp _ _ _ _ _ z7 x7) as [e1 e2].
  pose proof (FourY.first_law q d x y a1 b2 c1 e2) as initial.
  pose proof (FourY.inside_law q d x y a2 b2 c1 e2) as inner.
  pose proof (FourY.last_law q d x y a2 b1 c2 e1) as ending.
  pose proof (positive_law d x (squeeze_law q d a1 b2 c1 e2)) as ar.
  assert (v:volume p q d<>0).
  { apply (FourY.separate_law p q d xp (21083750/2000000000) (745691650/2000000000) (1831433470/2000000000)).
    - lra.
    - lra.
    - lra.
    - lra.
    - unfold probe,swing in h0. unfold strip in initial. unfold chord. lra.
    - unfold probe,swing in h1. unfold strip in inner. unfold chord. lra.
    - unfold probe,swing in h3. unfold strip in ending. unfold chord. lra. }
  split. exact (drawing_law _ _ _ leg v). rewrite outline_law.
  apply Rmult_lt_0_compat;[nra|exact ar].
Qed.

Theorem precision_law (n:nat) : Forces n Seven <-> (8<=n)%nat.
Proof.
  split.
  - intro got. destruct (Nat.le_gt_cases 8 n) as [z|z]. exact z.
    pose proof (proj2 (got _ _ _ rival_law (selection_law _ _ _ _ (alternative_law n z)))) as k.
    pose proof (proj2 ellipse_law). lra.
  - exact (ThreeX.image_law n).
Qed.
