From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents.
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

Definition altX : Q :=
  mkQ 38366464107000 1103468977938000 (-784083424000).

Definition altD : Q :=
  mkQ 1000000000000000 (-1900000000000) 956713920.

Definition omit9 : Q :=
  mkQ 379349185042719 451145368823284 (-800029177624).

Definition omit11 : Q :=
  mkQ 379349110356651 451145584585790 (-800181219730).

Definition omit13 : Q :=
  mkQ 379349090860541 451145733051293 (-800333253300).

Definition omit15 : Q :=
  mkQ 379349081884363 451145814231116 (-800485278299).

Definition Cell (n:nat) (m:Z) :=
  exists j:Z, ((2*j-1)*100000000000<=(2*m-1)*10^Z.of_nat n)%Z /\
              ((2*m+1)*10^Z.of_nat n<=(2*j+1)*100000000000)%Z.

Theorem align_law (n:nat) (m:Z) (c:Cell n m) (a b:K)
    (l:2*cast m-1<=200000000000*a) (u:200000000000*a<=2*cast m+1)
    (g:2*cast m-1<=200000000000*b) (h:200000000000*b<=2*cast m+1) : CoPrint n a b.
Proof.
  destruct c as [j [r s]]. apply IZR_le in r,s.
  rewrite !mult_IZR,!minus_IZR,!mult_IZR,<-pow_IZR in r.
  rewrite !mult_IZR,!plus_IZR,!mult_IZR,<-pow_IZR in s.
  assert (p:0<=10^n) by (apply pow_le;lra).
  pose proof (Rmult_le_compat_r _ _ _ p l).
  pose proof (Rmult_le_compat_r _ _ _ p u).
  pose proof (Rmult_le_compat_r _ _ _ p g).
  pose proof (Rmult_le_compat_r _ _ _ p h).
  exists j. unfold Seen. repeat split;lra.
Qed.

Definition Window (x p:Q) (w:K) (m:Z) :=
  (1<=m)%Z /\ (m<=99999999999)%Z /\
  swing 10 x base w ((2*cast m-1)/200000000000)<0 /\
  0<swing 10 x base w ((2*cast m+1)/200000000000) /\
  swing 10 p altD w ((2*cast m-1)/200000000000)<0 /\
  0<swing 10 p altD w ((2*cast m+1)/200000000000).

Theorem lower_law (n:nat) (m:Z) (x p:Q) (w:K)
    (c:Cell n m) (z:Window x p w m) : Agrees n x p altD w.
Proof.
  destruct z as [l [u [f [g [r s]]]]].
  apply IZR_le in l,u.
  set (i:=(2*cast m-1)/200000000000). set (j:=(2*cast m+1)/200000000000).
  assert (lo:0<=i) by (unfold i;lra). assert (o:i<j) by (unfold i,j;lra).
  assert (hi:j<=1) by (unfold j;lra).
  destruct (TimeBoxes.visit_law _ _ _ _ _ lo o hi f g) as [a [ha [al ah]]].
  destruct (TimeBoxes.visit_law _ _ _ _ _ lo o hi r s) as [b [hb [bl bh]]].
  exists a,b. split. exact ha. split. exact hb. apply (align_law n m c);unfold i,j in *;lra.
Qed.

Theorem common_law : Legal altD /\ Rising altX altD.
Proof.
  split.
  - intros t a b. unfold ClockAlgebra.val,altD.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. nra.
  - apply rise_law. intros s t a b c. assert (lo:0<=s*t) by nra.
    assert (hi:s*t<=1) by nra.
    unfold ImageForm.slopeGap,altX,altD.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
Qed.

Theorem omit9_law : Allowed altX omit9 altD /\ Oval altX omit9 altD.
Proof.
  destruct common_law as [leg inc].
  split.
  - split. exact leg. split. exact inc. apply rise_law.
    intros s t a b c. assert (lo:0<=s*t) by nra. assert (hi:s*t<=1) by nra.
    unfold ImageForm.slopeGap,omit9,altD.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
  - split.
    + apply drawing_law. exact leg.
      unfold ImageForm.volume,ImageForm.inner3,ImageForm.perp,altX,omit9,altD.
      cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
    + rewrite outline_law. unfold ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,altX,omit9,altD.
      cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
Qed.

Theorem omit11_law : Allowed altX omit11 altD /\ Oval altX omit11 altD.
Proof.
  destruct common_law as [leg inc].
  split.
  - split. exact leg. split. exact inc. apply rise_law.
    intros s t a b c. assert (lo:0<=s*t) by nra. assert (hi:s*t<=1) by nra.
    unfold ImageForm.slopeGap,omit11,altD.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
  - split.
    + apply drawing_law. exact leg.
      unfold ImageForm.volume,ImageForm.inner3,ImageForm.perp,altX,omit11,altD.
      cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
    + rewrite outline_law. unfold ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,altX,omit11,altD.
      cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
Qed.

Theorem omit13_law : Allowed altX omit13 altD /\ Oval altX omit13 altD.
Proof.
  destruct common_law as [leg inc].
  split.
  - split. exact leg. split. exact inc. apply rise_law.
    intros s t a b c. assert (lo:0<=s*t) by nra. assert (hi:s*t<=1) by nra.
    unfold ImageForm.slopeGap,omit13,altD.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
  - split.
    + apply drawing_law. exact leg.
      unfold ImageForm.volume,ImageForm.inner3,ImageForm.perp,altX,omit13,altD.
      cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
    + rewrite outline_law. unfold ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,altX,omit13,altD.
      cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
Qed.

Theorem omit15_law : Allowed altX omit15 altD /\ Oval altX omit15 altD.
Proof.
  destruct common_law as [leg inc].
  split.
  - split. exact leg. split. exact inc. apply rise_law.
    intros s t a b c. assert (lo:0<=s*t) by nra. assert (hi:s*t<=1) by nra.
    unfold ImageForm.slopeGap,omit15,altD.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
  - split.
    + apply drawing_law. exact leg.
      unfold ImageForm.volume,ImageForm.inner3,ImageForm.perp,altX,omit15,altD.
      cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
    + rewrite outline_law. unfold ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,altX,omit15,altD.
      cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
Qed.
