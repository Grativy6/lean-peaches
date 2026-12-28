From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival.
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

Definition leftEnd (m : K) :=
  (2*m-1)/2000000000000.

Definition rightEnd (m : K) :=
  (2*m+1)/2000000000000.

Definition Across (p d:Q) (w m:K) :=
  swing 10 p d w (leftEnd m)<0 /\ 0<swing 10 p d w (rightEnd m).
Definition Cell (p d:Q) (w m:K) :=
  swing 10 p d w (leftEnd m)<=0 /\ 0<=swing 10 p d w (rightEnd m).
Definition Source (p:Q) (w m:K) :=
  (exists i:Z,m=cast i) /\ 0<=leftEnd m /\ leftEnd m<rightEnd m /\
  rightEnd m<=1 /\ Across p base w m.

Theorem read_law (x p d:Q) (rise:Rising x base) (leg:Legal d) (inc:Rising p d)
    (w m:K) (z:Source x w m) (c:Agrees 12 x p d w) : Cell p d w m.
Proof.
  destruct z as [[j e] [lo [ab [hi [l r]]]]]. subst m.
  destruct c as [a [b [ha [[u [v y]] [i [p1 p2]]]]]].
  destruct (bound_law x base base_law rise _ _ _ _ ha lo ab l hi r) as [q t].
  pose proof (proj2 (Crossings.separate_law i (j-1)%Z _ _ p1 p2)) as left.
  pose proof (proj1 (Crossings.separate_law i j _ _ p1 p2)) as right.
  assert (h:leftEnd (cast j)<=b /\ b<=rightEnd (cast j)).
  { unfold leftEnd,rightEnd in *. rewrite !minus_IZR in left.
    specialize (left (ltac:(lra))). specialize (right (ltac:(lra))). split;lra. }
  destruct h as [hl hu]. split.
  - destruct (Req_dec (leftEnd (cast j)) b) as [k|k]. rewrite k,y;lra.
    pose proof (proj2 (travel_law p d leg inc w (leftEnd (cast j)) b lo (ltac:(lra)) v) y). lra.
  - destruct (Req_dec b (rightEnd (cast j))) as [k|k]. rewrite <-k,y;lra.
    pose proof (proj1 (travel_law p d leg inc w b (rightEnd (cast j)) u (ltac:(lra)) hi) y). lra.
Qed.

Theorem mimic_law (x p d:Q) (w m:K) (z:Source x w m)
    (c:Across p d w m) : Agrees 12 x p d w.
Proof.
  destruct z as [[j e] [lo [ab [hi [l r]]]]]. subst m.
  destruct (TimeBoxes.visit_law x base w _ _ lo ab hi l r) as [a [f [i k]]].
  destruct (TimeBoxes.visit_law p d w _ _ lo ab hi (proj1 c) (proj2 c)) as [b [g [s t]]].
  exists a,b. split. exact f. split. exact g. exists j.
  unfold Seen. unfold leftEnd,rightEnd in *. repeat split;lra.
Qed.

Theorem sourceX1_law : Source originX 1 10541865509.
Proof.
  split. exists 10541865509%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originX,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceX2_law : Source originX 3 101147140894.
Proof.
  split. exists 101147140894%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originX,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceX3_law : Source originX 5 191732889530.
Proof.
  split. exists 191732889530%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originX,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceX4_law : Source originX 7 282299118225.
Proof.
  split. exists 282299118225%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originX,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceX5_law : Source originX 9 372845833787.
Proof.
  split. exists 372845833787%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originX,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceX6_law : Source originX 11 463373043019.
Proof.
  split. exists 463373043019%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originX,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceX7_law : Source originX 13 553880752719.
Proof.
  split. exists 553880752719%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originX,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceX8_law : Source originX 15 644368969685.
Proof.
  split. exists 644368969685%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originX,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceX9_law : Source originX 17 734837700707.
Proof.
  split. exists 734837700707%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originX,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceX10_law : Source originX 19 825286952576.
Proof.
  split. exists 825286952576%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originX,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceX11_law : Source originX 21 915716732076.
Proof.
  split. exists 915716732076%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originX,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceY1_law : Source originY 9 156350375109.
Proof.
  split. exists 156350375109%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originY,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceY2_law : Source originY 11 377639585578.
Proof.
  split. exists 377639585578%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originY,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceY3_law : Source originY 13 598916371742.
Proof.
  split. exists 598916371742%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originY,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem sourceY4_law : Source originY 15 820180683318.
Proof.
  split. exists 820180683318%Z. reflexivity.
  unfold Across,leftEnd,rightEnd,swing,originY,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.
