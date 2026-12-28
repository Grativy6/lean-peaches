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

Definition point (p d : Q) (w i : K) :=
  swing 10 p d w (i / 20000000000000).

Theorem closer_law (n:nat) (g:(13<=n)%nat) (a b:K) (h:CoPrint n a b) :
    20000000000000*a-2<=20000000000000*b /\ 20000000000000*b<=20000000000000*a+2.
Proof.
  destruct h as [j [[l r] [u v]]].
  pose proof (Rle_pow 10 13 n (ltac:(lra)) g) as k.
  replace (10^13) with 10000000000000 in k by ring.
  split.
  - destruct (Rle_dec (20000000000000*a-2) (20000000000000*b));auto.
    assert (0<=(10^n-10000000000000)*(a-b)) by (apply Rmult_le_pos;lra). lra.
  - destruct (Rle_dec (20000000000000*b) (20000000000000*a+2));auto.
    assert (0<=(10^n-10000000000000)*(b-a)) by (apply Rmult_le_pos;lra). lra.
Qed.

Definition Narrow (x:Q) (w l u f:K) (j:Z) :=
  0<=l /\ u<=20000000000000 /\ l<=20*cast j-10 /\ 20*cast j+10<=u /\
  l+2<=f /\ f+3<=u /\ 20*cast j-10<=f /\ f+1<=20*cast j+10 /\
  point x base w f<0 /\ 0<point x base w (f+1).
Definition Bin (p d:Q) (w l u:K) := point p d w l<=0 /\ 0<=point p d w u.

Theorem timer_law (n:nat) (g:(12<=n)%nat) (a b f l u:K) (j:Z)
    (d:l<=20*cast j-10) (e:20*cast j+10<=u)
    (s:l+2<=f) (t:f+3<=u)
    (r:20*cast j-10<=f) (k:f+1<=20*cast j+10)
    (v:f<20000000000000*a) (y:20000000000000*a<f+1) (c:CoPrint n a b) :
    l<=20000000000000*b /\ 20000000000000*b<=u.
Proof.
  destruct (Nat.le_gt_cases 13 n) as [h|h].
  - destruct (closer_law n h _ _ c) as [q z]. split;lra.
  - assert (n=12%nat) by lia. subst n.
    destruct c as [i [p q]].
    pose proof (proj2 (Crossings.separate_law i (j-1)%Z _ _ p q)) as left.
    pose proof (proj1 (Crossings.separate_law i j _ _ p q)) as right.
    rewrite !minus_IZR in left.
    specialize (left (ltac:(lra))). specialize (right (ltac:(lra))). split;lra.
Qed.

Theorem bin_law (n:nat) (g:(12<=n)%nat) (x p d:Q) (rise:Rising x base)
    (leg:Legal d) (inc:Rising p d) (w l u f:K) (j:Z)
    (z:Narrow x w l u f j) (c:Agrees n x p d w) : Bin p d w l u.
Proof.
  destruct z as [A [B [C [D [E [F [G [H [I J]]]]]]]]].
  destruct c as [a [b [ha [[r [s y]] h]]]].
  destruct (bound_law x base base_law rise w (f/20000000000000) ((f+1)/20000000000000)
    a ha (ltac:(lra)) (ltac:(lra)) I (ltac:(lra)) J) as [q m].
  destruct (timer_law n g a b f l u j C D E F G H (ltac:(lra)) (ltac:(lra)) h) as [lo hi].
  split;unfold point.
  - destruct (Req_dec (l/20000000000000) b) as [k|k]. rewrite k,y. lra.
    pose proof (proj2 (travel_law _ _ leg inc w (l/20000000000000) b (ltac:(lra)) (ltac:(lra)) s) y). lra.
  - destruct (Req_dec b (u/20000000000000)) as [k|k]. rewrite <- k,y. lra.
    pose proof (proj1 (travel_law _ _ leg inc w b (u/20000000000000) r (ltac:(lra)) (ltac:(lra))) y). lra.
Qed.

Theorem bounds_law :
  Narrow originX 1 210837310170 210837310190 210837310175 10541865509%Z /\
  Narrow originX 5 3834657790589 3834657790610 3834657790591 191732889530%Z /\
  Narrow originX 9 7456916675730 7456916675750 7456916675746 372845833787%Z /\
  Narrow originX 15 12887379393688 12887379393710 12887379393690 644368969685%Z /\
  Narrow originX 21 18314334641510 18314334641532 18314334641529 915716732076%Z /\
  Narrow originY 9 3127007502170 3127007502190 3127007502179 156350375109%Z /\
  Narrow originY 11 7552791711550 7552791711570 7552791711561 377639585578%Z /\
  Narrow originY 13 11978327434828 11978327434850 11978327434830 598916371742%Z /\
  Narrow originY 15 16403613666350 16403613666370 16403613666364 820180683318%Z.
Proof.
  unfold Narrow,point,swing,originX,originY,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra.
Qed.
