From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable TileChoice SwapY FourRivals AllFour FineWindows OneAway Bump FineRates NewClock.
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

Local Abbreviation line := (ThreeKnots.line R Rplus Rmult).
Local Abbreviation step := (ThreeKnots.step R Rplus Rmult).
Local Abbreviation turn := (ThreeKnots.turn R Rplus Rmult Rminus).

Local Abbreviation shift := (Bump.shift R Rplus Rmult Rminus).
Local Abbreviation lifted := (Bump.lifted R Rplus Rmult Rminus).
Local Abbreviation swingTerm := (Bump.swingTerm R Rplus Rmult Rminus).

Definition extra (a b c e : K) :=
  shift originX a b (-2500000000*ratio originX base b) (tilt b c e * ratio originX base c - 2500000000 * sec originX b c).

Theorem unique_law (p q:Q) (a b c:K) (x:a<b) (y:b<c)
    (m:val p a=val q a) (n:val p b=val q b) (k:val p c=val q c) :
    forall t,val p t=val q t.
Proof.
  assert (red:forall s:K,val p s=val q s -> p2 (qa p-qa q) (qb p-qb q) (qc p-qc q) s=0).
  { intros s h. unfold ClockAlgebra.val in h. unfold ClockAlgebra.p2,ClockAlgebra.p1. lra. }
  destruct (quadratic_law _ _ _ _ _ _ x y (red _ m) (red _ n) (red _ k)) as [g [h i]].
  intros t. unfold ClockAlgebra.val.
  replace (qa p) with (qa q) by lra. replace (qb p) with (qb q) by lra. replace (qc p) with (qc q) by lra. reflexivity.
Qed.

Theorem extra_law (a b c e t:K) (l:0<=t) (r:t<=1) :
    val (extra a b c e) t-val (newD a b c e) t*ratio originX base t=
      (t-a)*(-2500000000*(ratio originX base b+(t-b)*sec originX b c-ratio originX base t)+
        tilt b c e*(t-b)*(ratio originX base c-ratio originX base t)).
Proof.
  assert (s:val base t*ratio originX base t=val originX t)
    by (unfold ratio;pose proof (base_law t l r);field;lra).
  unfold extra,newD. rewrite !(Bump.shift_law R 0 1 Rplus Rmult Rminus Ropp RTheory).
  unfold Bump.swingTerm. lra.
Qed.

Theorem through_law (a b c e:K) (l:0<=a) (x:a<b) (y:b<c) (z:c<e) (r:e<=1) :
    val (follow originX (newD a b c e) a b c) e =
      val (newD a b c e) e*ratio originX base e.
Proof.
  set (p:=extra a b c e). set (d:=newD a b c e).
  pose proof (Secants.first_law originX b c (ltac:(lra)) y (ltac:(lra))) as f.
  pose proof (Secants.first_law originX c e (ltac:(lra)) z r) as g.
  assert (q:ratio originX base c=ratio originX base b+(c-b)*sec originX b c) by lra.
  assert (t:ratio originX base e=ratio originX base c+(e-c)*sec originX c e) by lra.
  assert (i:val p a=val d a*ratio originX base a).
  { pose proof (extra_law a b c e a l (ltac:(lra))). unfold p,d. lra. }
  assert (j:val p b=val d b*ratio originX base b).
  { pose proof (extra_law a b c e b (ltac:(lra)) (ltac:(lra))). unfold p,d. lra. }
  assert (k:val p c=val d c*ratio originX base c).
  { pose proof (extra_law a b c e c (ltac:(lra)) (ltac:(lra))) as q0. rewrite q in q0. unfold p,d. rewrite q. lra. }
  destruct (matches_law originX d a b c l x y (ltac:(lra))) as [a1 [b1 c1]].
  pose proof (unique_law _ p _ _ _ x y (eq_trans a1 (eq_sym i)) (eq_trans b1 (eq_sym j)) (eq_trans c1 (eq_sym k))) as same.
  rewrite (same e). apply Rminus_diag_uniq.
  unfold p,d. rewrite (extra_law a b c e e (ltac:(lra)) r),t,q.
  pose proof (Secants.second_law originX b c e (ltac:(lra)) y z r) as h.
  pose proof (proj2 (proj2 (tune_law b c e (ltac:(lra)) y z r))) as m.
  rewrite (Bump.fourth_law R 0 1 Rplus Rmult Rminus Ropp RTheory b c e (-2500000000)
    (tilt b c e) (ratio originX base b) (sec originX b c) (sec originX c e) (turnRate originX b c e)),m,h. ring.
Qed.
