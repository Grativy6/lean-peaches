From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock.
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

Definition originX : Q :=
  mkQ 50815377200 1461588522072 1053987403.

Definition originY : Q :=
  mkQ 502437894672 598250497992 (-205264479).

Definition rivalX : Q :=
  mkQ 3836648 110346489 (-89375).

Definition rivalY : Q :=
  mkQ 37934910 45110760 (-84490).

Definition rivalD : Q :=
  mkQ 100000000 (-200000) 150.

Definition Hit (p d:Q) (w t:K) := 0<=t /\ t<=1 /\ swing 10 p d w t=0.
Definition CoPrint (n:nat) (a b:K) := exists i:Z,Seen i (2*10^n*a) /\ Seen i (2*10^n*b).
Definition Agrees (n:nat) (x p d:Q) (w:K) :=
  exists a b:K, Hit x base w a /\ Hit p d w b /\ CoPrint n a b.

Theorem pivot_law (t:K) :
    val originX t=val numX t-844*val base t /\ val originY t=val numY t+87*val base t.
Proof.
  unfold ClockAlgebra.val,originX,originY,numX,numY,base.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  split;ring.
Qed.

Theorem rise_law (p d:Q) (slope:forall s t:K,0<=s -> s<t -> t<=1 -> 0<slopeGap p d s t) :
    Rising p d.
Proof.
  intros s t l g r. unfold stride. rewrite (ImageForm.motion_law R 0 1 Rplus Rmult Rminus Ropp RTheory).
  apply Rmult_lt_0_compat. lra. exact (slope s t l g r).
Qed.

Theorem parent_law : Allowed originX originY base.
Proof.
  split. exact base_law. split;apply rise_law;intros s t a b c;assert (pos:0<=s*t) by nra.
  all: unfold ImageForm.slopeGap,originX,originY,base;
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd];lra.
Qed.

Theorem rival_law : Allowed rivalX rivalY rivalD.
Proof.
  split.
  - intros t a b. unfold ClockAlgebra.val,rivalD.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. nra.
  - split;apply rise_law;intros s t a b c;assert (pos:s*t<=1) by nra;assert (pos':0<=s*t) by nra.
    all: unfold ImageForm.slopeGap,rivalX,rivalY,rivalD;
      cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd];lra.
Qed.

Theorem ellipse_law : Oval rivalX rivalY rivalD.
Proof.
  split. apply drawing_law. exact (proj1 rival_law).
  - unfold ImageForm.volume,ImageForm.inner3,ImageForm.perp,rivalX,rivalY,rivalD.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
  - rewrite outline_law. unfold ImageForm.volume,ImageForm.inner3,ImageForm.perp,ImageForm.area,rivalX,rivalY,rivalD.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
Qed.

Theorem travel_law (p d:Q) (leg:Legal d) (rise:Rising p d) (w a b:K)
    (lo:0<=a) (lt:a<b) (hi:b<=1) :
    (swing 10 p d w a=0 -> 0<swing 10 p d w b) /\
    (swing 10 p d w b=0 -> swing 10 p d w a<0).
Proof.
  pose proof (leg a lo (ltac:(lra))) as x. pose proof (leg b (ltac:(lra)) hi) as y.
  assert (e:swing 10 p d w b*val d a-swing 10 p d w a*val d b=20*stride p d a b)
    by (unfold swing,stride;ring).
  pose proof (rise a b lo lt hi) as z.
  split;intros k;rewrite k in e;nra.
Qed.

Theorem bound_law (p d:Q) (leg:Legal d) (rise:Rising p d) (w a b t:K) (hit:Hit p d w t)
    (lo:0<=a) (ab:a<b) (l:swing 10 p d w a<0) (hi:b<=1) (r:0<swing 10 p d w b) :
    a<t /\ t<b.
Proof.
  destruct hit as [x [y z]]. split.
  - destruct (Rtotal_order a t) as [u|[u|u]]. exact u. subst a;lra.
    pose proof (proj1 (travel_law _ _ leg rise w t a x u (ltac:(lra))) z). lra.
  - destruct (Rtotal_order t b) as [u|[u|u]]. exact u. subst b;lra.
    pose proof (proj2 (travel_law _ _ leg rise w b t (ltac:(lra)) u y) z). lra.
Qed.

Theorem close_law (n:nat) (g:(9<=n)%nat) (a b:K) (h:CoPrint n a b) :
    2000000000*a-2<=2000000000*b /\ 2000000000*b<=2000000000*a+2.
Proof.
  destruct h as [j [[l r] [u v]]].
  pose proof (Rle_pow 10 9 n (ltac:(lra)) g) as k.
  replace (10^9) with 1000000000 in k by ring.
  split.
  - destruct (Rle_dec (2000000000*a-2) (2000000000*b));auto.
    assert (0<=(10^n-1000000000)*(a-b)) by (apply Rmult_le_pos;lra). lra.
  - destruct (Rle_dec (2000000000*b) (2000000000*a+2));auto.
    assert (0<=(10^n-1000000000)*(b-a)) by (apply Rmult_le_pos;lra). lra.
Qed.
