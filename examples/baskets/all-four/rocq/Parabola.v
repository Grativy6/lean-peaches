From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots Secants.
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

Local Abbreviation step := (ThreeKnots.step R Rplus Rmult).
Local Abbreviation turn := (ThreeKnots.turn R Rplus Rmult Rminus).
Local Abbreviation curve := (ThreeKnots.curve R Rplus Rmult Rminus).
Local Abbreviation line := (ThreeKnots.line R Rplus Rmult).



Definition SmallTurn (p:Q) := 1/5<qb p /\ qb p<7/5 /\ -(1/100)<qc p /\ qc p<1/100.

Theorem up_law (p:Q) (h:SmallTurn p) : Rising p flat.
Proof.
  intros s t l g r. destruct h as [hp [_ [lo hi]]].
  assert (a:0<=s+t) by lra. assert (b:s+t<=2) by lra.
  assert (pos:0<qb p+qc p*(s+t)) by nra.
  assert (e:stride p flat s t=(t-s)*(qb p+qc p*(s+t))).
  { unfold stride,flat,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. ring. }
  rewrite e. apply Rmult_lt_0_compat;lra.
Qed.

Theorem small_law (a b c:K) (x:0<=a) (y:a<b) (z:b<c) (v:c<=1) :
    (SmallTurn (fit originX a b c) /\ 1/1000<qc (fit originX a b c)) /\
    (SmallTurn (fit originY a b c) /\ qc (fit originY a b c)<1/10000).
Proof.
  destruct (range_law a b x y (ltac:(lra))) as [s [t [h k]]].
  destruct (rate_law a b c x y z v) as [m [n [u i]]].
  assert (e:0<=a+b) by lra. assert (f:a+b<=2) by lra.
  unfold SmallTurn,fit,ThreeKnots.curve.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;first [lra|nra].
Qed.

Theorem parabola_law (p q:Q)
    (x:SmallTurn p /\ 1/1000<qc p) (y:SmallTurn q /\ qc q<1/10000) :
    Allowed p q flat /\ Drawn p q flat /\ outline p q flat=0.
Proof.
  assert (vol:volume p q flat<>0).
  { unfold ImageForm.volume,ImageForm.inner3,ImageForm.perp,flat.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
    destruct x as [[j [k _]] a]. destruct y as [[s _] b].
    assert (1/1000* (1/5)<qc p*qb q) by nra.
    pose proof (Rmult_lt_compat_l (qb p) _ _ (ltac:(lra)) b).
    lra. }
  split. exact (conj flat_law (conj (up_law _ (proj1 x)) (up_law _ (proj1 y)))).
  split. exact (drawing_law _ _ _ flat_law vol). rewrite outline_law.
  unfold ImageForm.area,flat. cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. ring.
Qed.
