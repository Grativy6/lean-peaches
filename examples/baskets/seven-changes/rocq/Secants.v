From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots.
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

Definition sec (p : Q) (a b : K) :=
  slopeGap p base a b / (val base a*val base b).

Definition turnRate (p : Q) (a b c : K) :=
  (turn p base b-sec p a b*val base b*step base a c)/(val base b*val base c).

Definition fit (p : Q) (a b c : K) :=
  curve (ratio p base a) (sec p a b) (turnRate p a b c) a b.

Definition flat : Q :=
  mkQ 1 0 0.

Theorem flat_law : Legal flat.
Proof.
  intros t _ _. unfold flat,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
Qed.

Theorem first_law (p:Q) (a b:K) (x:0<=a) (y:a<b) (z:b<=1) :
    ratio p base b-ratio p base a=(b-a)*sec p a b.
Proof.
  pose proof (base_law a x (ltac:(lra))) as h.
  pose proof (base_law b (ltac:(lra)) z) as j.
  unfold ratio,sec.
  apply Rmult_eq_reg_r with (r:=val base a*val base b);[|nra].
  replace ((val p b/val base b-val p a/val base a)*(val base a*val base b)) with
    (val p b*val base a-val p a*val base b) by (field;lra).
  rewrite (ImageForm.motion_law R 0 1 Rplus Rmult Rminus Ropp RTheory). field;lra.
Qed.

Theorem second_law (p:Q) (a b c:K) (x:0<=a) (y:a<b) (z:b<c) (v:c<=1) :
    sec p b c=sec p a b+(c-a)*turnRate p a b c.
Proof.
  pose proof (base_law a x (ltac:(lra))) as A.
  pose proof (base_law b (ltac:(lra)) (ltac:(lra))) as B.
  pose proof (base_law c (ltac:(lra)) v) as C.
  assert (e:sec p a b*(val base a*val base b)=slopeGap p base a b) by (unfold sec;field;lra).
  pose proof (change_law R 0 1 Rplus Rmult Rminus Ropp RTheory p base a b c) as j.
  pose proof (difference_law R 0 1 Rplus Rmult Rminus Ropp RTheory base a c) as h.
  apply (f_equal (fun t=>sec p a b*val base b*t)) in h. cbv beta in h.
  apply Rmult_eq_reg_r with (r:=val base b*val base c);[|nra].
  unfold turnRate.
  replace (sec p b c*(val base b*val base c)) with (slopeGap p base b c) by (unfold sec;field;lra).
  rewrite Rmult_plus_distr_r.
  replace ((c-a)*((turn p base b-sec p a b*val base b*step base a c)/(val base b*val base c))*
    (val base b*val base c)) with ((c-a)*(turn p base b-sec p a b*val base b*step base a c)) by (field;lra).
  lra.
Qed.

Theorem interpolate_law (p:Q) (a b c:K) (x:0<=a) (y:a<b) (z:b<c) (v:c<=1) :
    ratio (fit p a b c) flat a=ratio p base a /\
    ratio (fit p a b c) flat b=ratio p base b /\
    ratio (fit p a b c) flat c=ratio p base c.
Proof.
  assert (unit:forall t:K,val flat t=1).
  { intros t. unfold flat,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. ring. }
  pose proof (Secants.first_law p a b x y (ltac:(lra))) as A.
  pose proof (Secants.first_law p b c (ltac:(lra)) z v) as B.
  rewrite (Secants.second_law p a b c x y z v) in B.
  assert (pos:forall t:K,ratio (fit p a b c) flat t =
      ratio p base a+(t-a)*(sec p a b+turnRate p a b c*(t-b))).
  { intros t. unfold ratio at 1. rewrite unit. unfold fit.
    rewrite (position_law R 0 1 Rplus Rmult Rminus Ropp RTheory). field. }
  rewrite !pos. split. ring. split;lra.
Qed.

Theorem size_law (a:K) (lo:0<=a) (hi:a<=1) :
    1320000000000<val base a /\ val base a<1330000000000.
Proof.
  unfold base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. split;nra.
Qed.

Theorem range_law (a b:K) (x:0<=a) (y:a<b) (z:b<=1) :
    1<sec originX a b /\ sec originX a b<6/5 /\ 2/5<sec originY a b /\ sec originY a b<1/2.
Proof.
  destruct (size_law a x (ltac:(lra))) as [la ha].
  destruct (size_law b (ltac:(lra)) z) as [lb hb].
  assert (pos:0<val base a*val base b) by nra.
  assert (lo:1320000000000*1320000000000<val base a*val base b) by nra.
  assert (hi:val base a*val base b<1330000000000*1330000000000) by nra.
  assert (ab:0<=a*b) by nra. assert (ba:a*b<=1) by nra.
  assert (g:1930000000000000000000000<slopeGap originX base a b /\
      slopeGap originX base a b<1940000000000000000000000 /\
      790000000000000000000000<slopeGap originY base a b /\
      slopeGap originY base a b<800000000000000000000000).
  { unfold ImageForm.slopeGap,originX,originY,base.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (aux:forall p,sec p a b*(val base a*val base b)=slopeGap p base a b)
    by (intros p;unfold sec;field;clear -la lb;lra).
  repeat split;apply (Rmult_lt_reg_r (val base a*val base b));try exact pos;rewrite aux;lra.
Qed.

Theorem rate_law (a b c:K) (x:0<=a) (y:a<b) (z:b<c) (v:c<=1) :
    1/1000<turnRate originX a b c /\ turnRate originX a b c<1/100 /\
    -(1/100)<turnRate originY a b c /\ turnRate originY a b c<1/10000.
Proof.
  destruct (range_law a b x y (ltac:(lra))) as [A [B [C E]]].
  destruct (size_law b (ltac:(lra)) (ltac:(lra))) as [f g].
  destruct (size_law c (ltac:(lra)) v) as [i j].
  assert (pos:0<val base b*val base c) by (clear -f i;nra).
  assert (lo:1320000000000*1320000000000<val base b*val base c) by (clear -f i;nra).
  assert (hi:val base b*val base c<1330000000000*1330000000000) by (clear -g j f i;nra).
  assert (measurements:1390000000000000000000<turn originX base b /\ turn originX base b<1410000000000000000000 /\
      -280000000000000000000<turn originY base b /\ turn originY base b< -269000000000000000000 /\
      620000000< -step base a c /\ -step base a c<630000000).
  { unfold ThreeKnots.turn,ThreeKnots.step,originX,originY,base.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct measurements as [tx [ux [ty [uy [s t]]]]].
  assert (lb:1320000000000<sec originX a b*val base b) by (clear -A f;nra).
  assert (ub:sec originX a b*val base b<6/5*1330000000000) by (clear -B g f;nra).
  assert (vb:sec originY a b*val base b<1/2*1330000000000) by (clear -E g f;nra).
  assert (m:1320000000000*620000000<sec originX a b*val base b*(-step base a c)) by (clear -lb s;nra).
  assert (r:sec originX a b*val base b*(-step base a c)<6/5*1330000000000*630000000) by (clear -ub t s;nra).
  assert (yb:0<sec originY a b*val base b) by (clear -C f;nra).
  assert (j1:0<sec originY a b*val base b*(-step base a c)) by (clear -yb s;nra).
  assert (j2:sec originY a b*val base b*(-step base a c)<1/2*1330000000000*630000000) by (clear -vb t s;nra).
  assert (aux:forall p,turnRate p a b c*(val base b*val base c)=
    turn p base b-sec p a b*val base b*step base a c) by (intros p;unfold turnRate;field;clear -f i;lra).
  repeat split;apply (Rmult_lt_reg_r (val base b*val base c));try exact pos;rewrite aux;lra.
Qed.
