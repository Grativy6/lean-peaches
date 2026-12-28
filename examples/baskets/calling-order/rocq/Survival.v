From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable TileChoice SwapY FourRivals AllFour FineWindows OneAway.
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



Definition FiveX (w:K) := w=1 \/ w=5 \/ w=9 \/ w=15 \/ w=21.
Definition FourY (w:K) := w=9 \/ w=11 \/ w=13 \/ w=15.
Definition cut (X:K->Prop) (v w:K) := X w /\ w<>v.
Definition Safe (n:nat) (X Y:K->Prop) :=
  (forall v,Decides n (cut X v) Y) /\ (forall v,Decides n X (cut Y v)).

Theorem losesX_law (v:K) : Three (cut FiveX v).
Proof.
  assert (a:1<>v -> Use (cut FiveX v) 1) by (unfold Use,XWall,cut,FiveX;intros;split;[left|split;[left|]];auto).
  assert (b:5<>v -> Use (cut FiveX v) 5) by (unfold Use,XWall,cut,FiveX;intros;split;[right;right;left|split;[right;left|]];auto).
  assert (c:9<>v -> Use (cut FiveX v) 9) by (unfold Use,XWall,cut,FiveX;intros;split;[do 4 right;left|split;[do 2 right;left|]];auto).
  assert (d:15<>v -> Use (cut FiveX v) 15) by (unfold Use,XWall,cut,FiveX;intros;split;[do 7 right;left|split;[do 3 right;left|]];auto).
  destruct (Req_dec 1 v) as [j|j].
  - exists 5,9,15. split. apply b;lra. split. apply c;lra. split. apply d;lra. split;lra.
  - destruct (Req_dec 5 v) as [k|k].
    + exists 1,9,15. split. exact (a j). split. apply c;lra. split. apply d;lra. split;lra.
    + destruct (Req_dec 9 v) as [t|t].
      * exists 1,5,15. split. exact (a j). split. exact (b k). split. apply d;lra. split;lra.
      * exists 1,5,9. split. exact (a j). split. exact (b k). split. exact (c t). split;lra.
Qed.

Theorem losesY_law (n:nat) (g:(12<=n)%nat) (v:K) : Decides n FiveX (cut FourY v).
Proof.
  intros p q d ok xs ys. destruct FineWindows.bounds_law as [a [b [c [e [f [k [l [m u]]]]]]]].
  pose proof (bin_law n g originX p d (proj1 (proj2 parent_law)) (proj1 ok) (proj1 (proj2 ok))) as x.
  pose proof (bin_law n g originY q d (proj2 (proj2 parent_law)) (proj1 ok) (proj2 (proj2 ok))) as y.
  pose proof (x _ _ _ _ _ a (xs 1 (ltac:(unfold Use,XWall,FiveX;split;left;reflexivity)))) as s0.
  pose proof (x _ _ _ _ _ b (xs 5 (ltac:(unfold Use,XWall,FiveX;split;[do 2 right|right];left;reflexivity)))) as s1.
  pose proof (x _ _ _ _ _ c (xs 9 (ltac:(unfold Use,XWall,FiveX;split;[do 4 right|do 2 right];left;reflexivity)))) as s2.
  pose proof (x _ _ _ _ _ e (xs 15 (ltac:(unfold Use,XWall,FiveX;split;[do 7 right|do 3 right];left;reflexivity)))) as s3.
  pose proof (x _ _ _ _ _ f (xs 21 (ltac:(unfold Use,XWall,FiveX;split;[do 10 right|do 4 right];reflexivity)))) as s4.
  destruct ys as [r [s [t z]]].
  pose (s5:=fun h:9<>v=>y _ _ _ _ _ k (r (@conj (FourY 9) (9<>v) (ltac:(unfold FourY;left;reflexivity)) h))).
  pose (s6:=fun h:11<>v=>y _ _ _ _ _ l (s (@conj (FourY 11) (11<>v) (ltac:(unfold FourY;right;left;reflexivity)) h))).
  pose (s7:=fun h:13<>v=>y _ _ _ _ _ m (t (@conj (FourY 13) (13<>v) (ltac:(unfold FourY;right;right;left;reflexivity)) h))).
  pose (s8:=fun h:15<>v=>y _ _ _ _ _ u (z (@conj (FourY 15) (15<>v) (ltac:(unfold FourY;do 3 right;reflexivity)) h))).
  destruct (Req_dec 9 v) as [i|i].
  - exact (loss1_law p q d ok s0 s1 s2 s3 s4 (s6 (ltac:(lra))) (s7 (ltac:(lra))) (s8 (ltac:(lra)))).
  - destruct (Req_dec 11 v) as [j|j].
    + exact (loss2_law p q d ok s0 s1 s2 s3 s4 (s5 i) (s7 (ltac:(lra))) (s8 (ltac:(lra)))).
    + destruct (Req_dec 13 v) as [o|o].
      * exact (loss3_law p q d ok s0 s1 s2 s3 s4 (s5 i) (s6 j) (s8 (ltac:(lra)))).
      * exact (loss4_law p q d ok s0 s1 s2 s3 s4 (s5 i) (s6 j) (s7 o)).
Qed.

Theorem price_law (n:nat) (X Y:K->Prop) (ok:Safe n X Y) : (12<=n)%nat.
Proof.
  destruct (Nat.le_gt_cases 12 n) as [u|h]. exact u.
  destruct (proj1 (vertical_law n (ltac:(lia)) _ _ (proj2 ok 9))) as [_ z].
  exfalso. exact (z eq_refl).
Qed.

Theorem nine_law (n:nat) : Safe n FiveX FourY <-> (12<=n)%nat.
Proof.
  split. exact (price_law n _ _). intros g. split.
  - intros v. apply (enough_law n (ltac:(lia)) _ _ (losesX_law v)).
    unfold EveryY,FourY. repeat split;auto.
  - exact (losesY_law n g).
Qed.

Theorem any_law (n:nat) : (exists X Y, Safe n X Y) <-> (12<=n)%nat.
Proof.
  split.
  - intros [X [Y h]]. exact (price_law n X Y h).
  - intros h. exists FiveX,FourY. exact (proj2 (nine_law n) h).
Qed.
