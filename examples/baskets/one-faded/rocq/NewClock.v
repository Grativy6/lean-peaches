From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable TileChoice SwapY FourRivals AllFour FineWindows OneAway Bump FineRates.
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

Definition tilt (a b c : K) :=
  2500000000*turnRate originX a b c / sec originX b c.

Definition newD (a b c e : K) :=
  shift base a b (-2500000000) (tilt b c e).

Definition lead (p h : Q) (a b : K) :=
  val h b*sec p a b.

Definition nextTerm (p h : Q) (a b c : K) :=
  step h b c*sec p a b+val h c*turnRate p a b c.

Definition follow (p h : Q) (a b c : K) :=
  lifted h a b (ratio p base a) (lead p h a b) (nextTerm p h a b c).

Definition Light (h:Q) :=
  (forall t:K,0<=t -> t<=1 -> 1300000000000<val h t /\ val h t<1400000000000) /\
  (forall s t:K,0<=s -> s<=1 -> 0<=t -> t<=1 -> -4000000000<step h s t /\ step h s t<4000000000).

Theorem tune_law (a b c:K) (x:0<=a) (y:a<b) (z:b<c) (v:c<=1) :
    2870000<tilt a b c /\ tilt a b c<3300000 /\
    tilt a b c*sec originX b c=2500000000*turnRate originX a b c.
Proof.
  destruct (finer_law b c (ltac:(lra)) z v) as [u [w _]].
  destruct (steeper_law a b c x y z v) as [l [r _]].
  assert (p:0<sec originX b c) by lra.
  assert (e:tilt a b c*sec originX b c=2500000000*turnRate originX a b c) by (unfold tilt;field;lra).
  split. apply (Rmult_lt_reg_r (sec originX b c));lra.
  split. apply (Rmult_lt_reg_r (sec originX b c));lra. exact e.
Qed.

Theorem shape_law (a b c e:K) (w:0<=a) (x:a<b) (y:b<c) (z:c<e) (v:e<=1) :
    Light (newD a b c e) /\ area (newD a b c e)<0.
Proof.
  destruct (tune_law b c e (ltac:(lra)) y z v) as [u [t _]].
  set (d:=newD a b c e).
  assert (first:1320000000000<qa d /\ qa d<1340000000000).
  { assert (ab:0<=a*b /\ a*b<=1) by (split;nra).
    assert (p:0<=a*b*tilt b c e /\ a*b*tilt b c e<=3300000) by (clear -ab t u;split;nra).
    unfold d,newD,Bump.shift,base. cbn [ClockAlgebra.qa ClockAlgebra.mkQ fst]. split;lra. }
  assert (mid:-3130000000<qb d /\ qb d<0).
  { assert (s:0<=a+b /\ a+b<=2) by (split;lra).
    unfold d,newD,Bump.shift,base. cbn [ClockAlgebra.qb ClockAlgebra.mkQ fst snd]. clear -u t s. split;nra. }
  assert (last:1880000<qc d /\ qc d<2400000).
  { unfold d,newD,Bump.shift,base. cbn [ClockAlgebra.qc ClockAlgebra.mkQ fst snd]. split;lra. }
  split.
  - split.
    + intros s l h. assert (q:0<=s*s /\ s*s<=1) by (clear -l h;split;nra).
      unfold ClockAlgebra.val. clear -q l h mid last first. split;nra.
    + intros r s l h i k. assert (q:0<=r+s /\ r+s<=2) by (split;lra).
      unfold ThreeKnots.step. clear -q mid last. split;nra.
  - unfold ImageForm.area. clear -first mid last. nra.
Qed.

Theorem legal_law (h:Q) (lit:Light h) : Legal h.
Proof. intros t l r. pose proof (proj1 (proj1 lit t l r)). lra. Qed.

Theorem rises_law (h:Q) (lit:Light h) (a b q u v:K) (l:0<=a) (o:a<b) (r:b<=1)
    (j:500000000000<u) (k:u<1700000000000) (m:-25000000000<v) (g:v<25000000000) :
    Rising (lifted h a b q u v) h.
Proof.
  intros s t ps lt hi.
  destruct (proj1 lit s ps (ltac:(lra))) as [loD hiD].
  destruct (proj2 lit s t ps (ltac:(lra)) (ltac:(lra)) hi) as [loT hiT].
  assert (j1:-2<=s+t-a-b<=2) by (split;lra).
  assert (j2:-1<=s-a<=1) by (split;lra).
  assert (j3:-1<=s-b<=1) by (split;lra).
  assert (j5:-50000000000<=v*(s+t-a-b)) by (clear -j1 m g;nra).
  assert (j6:-25000000000<=(s-b)*v<=25000000000) by (clear -j3 m g;split;nra).
  assert (q1:-1800000000000<=u+(s-b)*v<=1800000000000) by (split;lra).
  assert (j7:-1800000000000<=swingTerm a b u v s<=1800000000000)
    by (unfold Bump.swingTerm;clear -q1 j2;split;nra).
  assert (j9:swingTerm a b u v s*step h s t<=7200000000000000000000) by (clear -j7 loT hiT;nra).
  assert (y0:450000000000<=u+v*(s+t-a-b)) by lra.
  assert (y1:450000000000*1300000000000<=(u+v*(s+t-a-b))*val h s) by (clear -y0 loD;nra).
  unfold stride. rewrite (Bump.stride_law R 0 1 Rplus Rmult Rminus Ropp RTheory).
  apply Rmult_lt_0_compat;lra.
Qed.

Theorem follow_law (p h:Q) (lit:Light h) (a b c:K) (x:0<=a) (y:a<b) (z:b<c) (v:c<=1)
    (row:p=originX \/ p=originY) : Rising (follow p h a b c) h.
Proof.
  destruct (range_law a b x y (ltac:(lra))) as [lx [ux [ly uy]]].
  destruct (rate_law a b c x y z v) as [rx [tx [ry ty]]].
  assert (s:2/5<sec p a b<6/5) by (destruct row as [->| ->];split;lra).
  assert (k:-(1/100)<turnRate p a b c<1/100) by (destruct row as [->| ->];split;lra).
  destruct (proj1 lit b (ltac:(lra)) (ltac:(lra))) as [b0 b1].
  destruct (proj1 lit c (ltac:(lra)) v) as [c0 c1].
  destruct (proj2 lit b c (ltac:(lra)) (ltac:(lra)) (ltac:(lra)) v) as [l r].
  assert (d:-5000000000<step h b c*sec p a b<5000000000) by (clear -s l r;split;nra).
  assert (e:-15000000000<val h c*turnRate p a b c<15000000000) by (clear -k c0 c1;split;nra).
  apply rises_law. exact lit. exact x. exact y. lra.
  - unfold lead. clear -s b0 b1. nra.
  - unfold lead. clear -s b0 b1. nra.
  - unfold nextTerm. lra.
  - unfold nextTerm. lra.
Qed.

Theorem matches_law (p h:Q) (a b c:K) (x:0<=a) (y:a<b) (z:b<c) (v:c<=1) :
    val (follow p h a b c) a=val h a*ratio p base a /\
    val (follow p h a b c) b=val h b*ratio p base b /\
    val (follow p h a b c) c=val h c*ratio p base c.
Proof.
  pose proof (Secants.first_law p a b x y (ltac:(lra))) as e.
  pose proof (Secants.first_law p b c (ltac:(lra)) z v) as f.
  rewrite (Secants.second_law p a b c x y z v) in f.
  unfold follow,lead,nextTerm.
  split.
  - rewrite (lift_law R 0 1 Rplus Rmult Rminus Ropp RTheory). unfold Bump.swingTerm. ring.
  - split.
    + rewrite (lift_law R 0 1 Rplus Rmult Rminus Ropp RTheory). unfold Bump.swingTerm.
      apply (f_equal (fun t=>val h b*t)) in e. cbv beta in e. lra.
    + rewrite (Bump.third_law R 0 1 Rplus Rmult Rminus Ropp RTheory). f_equal. lra.
Qed.
