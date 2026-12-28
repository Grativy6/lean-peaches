From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell.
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



Definition Frame (d:Q) :=
  val d 1200 < 0 /\ -qa d < 100*qb d /\ 100*qb d < qa d /\
    -qa d < 50000*qc d /\ 50000*qc d < qa d.
Definition East (p d:Q) :=
  38336*val d 0 < 1000000*val p 0 /\ 1000000*val p (1/2) < 590496*val d (1/2) /\
    1143192*val d 1 < 1000000*val p 1.
Definition North (q d:Q) :=
  1000000*val q 0 < 379360*val d 0 /\ 605286*val d (1/2) < 1000000*val q (1/2) /\
    1000000*val q 1 < 831284*val d 1.

Theorem discriminant_law (d:Q) (h:Legal d) (z:val d 1200<0) : 0<area d.
Proof.
  assert (a:0<qa d) by (pose proof (h 0 (ltac:(lra)) (ltac:(lra))) as f;unfold ClockAlgebra.val in f;lra).
  assert (b:qa d*val d 1200<0) by nra.
  pose proof (Rle_0_sqr (qa d+600*qb d)) as s. unfold Rsqr in s.
  unfold ClockAlgebra.val in b. unfold ImageForm.area. lra.
Qed.

Theorem verdict_law (p q d:Q) (ok:Allowed p q d) (f:Frame d) (x:East p d) (y:North q d) :
    Hyper p q d.
Proof.
  destruct x as [a [b c]]. destruct y as [u [v w]].
  assert (l:chord p q d 0<0) by (pose proof (proj1 ok 0 (ltac:(lra)) (ltac:(lra)));unfold chord;lra).
  assert (m:0<chord p q d (1/2)) by (pose proof (proj1 ok (1/2) (ltac:(lra)) (ltac:(lra)));unfold chord;lra).
  assert (r:chord p q d 1<0) by (pose proof (proj1 ok 1 (ltac:(lra)) (ltac:(lra)));unfold chord;lra).
  pose proof (ConicClock.span_law p q d (proj1 (proj2 ok)) l m r) as z.
  split. exact (drawing_law _ _ _ (proj1 ok) z).
  rewrite outline_law. apply Rmult_lt_0_compat. nra. exact (discriminant_law _ (proj1 ok) (proj1 f)).
Qed.
