From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes.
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



Definition Selected (n:nat) (p q d:Q) :=
  Agrees n originX p d 1 /\
  Agrees n originX p d 9 /\
  Agrees n originX p d 15 /\
  Agrees n originX p d 21 /\
  Agrees n originY q d 9 /\
  Agrees n originY q d 11 /\
  Agrees n originY q d 13 /\
  Agrees n originY q d 15.

Definition AllEvents (n:nat) (p q d:Q) :=
  Selected n p q d /\
  Agrees n originX p d 3 /\
  Agrees n originX p d 5 /\
  Agrees n originX p d 7 /\
  Agrees n originX p d 11 /\
  Agrees n originX p d 13 /\
  Agrees n originX p d 17 /\
  Agrees n originX p d 19.



Theorem guides_law :
  Guide originX 1 21083729 21083750 21083731 1054187%Z /\
  Guide originX 9 745691650 745691670 745691667 37284583%Z /\
  Guide originX 15 1288737930 1288737950 1288737939 64436897%Z /\
  Guide originX 21 1831433450 1831433470 1831433464 91571673%Z /\
  Guide originY 9 312700748 312700770 312700750 15635038%Z /\
  Guide originY 11 755279169 755279190 755279171 37763959%Z /\
  Guide originY 13 1197832730 1197832750 1197832743 59891637%Z /\
  Guide originY 15 1640361350 1640361370 1640361366 82018068%Z.
Proof.
  unfold Guide,probe,swing,originX,originY,base,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;lra.
Qed.

Theorem upper_law (n:nat) (g:(8<=n)%nat) (p q d:Q) (ok:Allowed p q d)
    (rec:Selected n p q d) : Hyper p q d.
Proof.
  destruct guides_law as [z0 [z1 [z2 [z3 [z4 [z5 [z6 z7]]]]]]].
  destruct rec as [x0 [x1 [x2 [x3 [x4 [x5 [x6 x7]]]]]]].
  destruct parent_law as [_ [xp yp]].
  pose proof ok as keep. destruct keep as [leg [xq yq]].
  assert (init:0<qa d) by (pose proof (leg 0 (ltac:(lra)) (ltac:(lra))) as r;unfold ClockAlgebra.val in r;lra).
  destruct (box_law n g _ _ _ xp leg xq _ _ _ _ _ z0 x0) as [l0 u0].
  destruct (box_law n g _ _ _ xp leg xq _ _ _ _ _ z1 x1) as [l1 u1].
  destruct (box_law n g _ _ _ xp leg xq _ _ _ _ _ z2 x2) as [l2 u2].
  destruct (box_law n g _ _ _ xp leg xq _ _ _ _ _ z3 x3) as [l3 u3].
  destruct (box_law n g _ _ _ yp leg yq _ _ _ _ _ z4 x4) as [l4 u4].
  destruct (box_law n g _ _ _ yp leg yq _ _ _ _ _ z5 x5) as [l5 u5].
  destruct (box_law n g _ _ _ yp leg yq _ _ _ _ _ z6 x6) as [l6 u6].
  destruct (box_law n g _ _ _ yp leg yq _ _ _ _ _ z7 x7) as [l7 u7].
  apply (fit_law p q d ok).
  - exact (FourSigns.left_law p q d init u0 l1 u2 l3 l4 u5 l6 u7).
  - exact (FourSigns.center_law p q d init u0 l1 u2 l3 l4 u5 l6 u7).
  - exact (FourSigns.right_law p q d init u0 l1 u2 u3 l4 u5 l6 l7).
  - exact (FourSigns.far_law p q d init l0 u1 l2 u3 l4 u5 l6 u7).
Qed.

Theorem brackets_law :
  Brackets originX rivalX 1 105419%Z /\
  Brackets originX rivalX 9 3728458%Z /\
  Brackets originX rivalX 15 6443690%Z /\
  Brackets originX rivalX 21 9157167%Z /\
  Brackets originY rivalY 9 1563504%Z /\
  Brackets originY rivalY 11 3776396%Z /\
  Brackets originY rivalY 13 5989164%Z /\
  Brackets originY rivalY 15 8201807%Z /\
  Brackets originX rivalX 3 1011471%Z /\
  Brackets originX rivalX 5 1917329%Z /\
  Brackets originX rivalX 7 2822991%Z /\
  Brackets originX rivalX 11 4633730%Z /\
  Brackets originX rivalX 13 5538808%Z /\
  Brackets originX rivalX 17 7348377%Z /\
  Brackets originX rivalX 19 8252870%Z.
Proof.
  unfold Brackets,swing,originX,originY,base,rivalX,rivalY,rivalD,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;first [apply Z.le_refl|lra|lia].
Qed.

Theorem aligned_law (n:nat) (h:(n<8)%nat) :
  Nested n 105419%Z /\
  Nested n 3728458%Z /\
  Nested n 6443690%Z /\
  Nested n 9157167%Z /\
  Nested n 1563504%Z /\
  Nested n 3776396%Z /\
  Nested n 5989164%Z /\
  Nested n 8201807%Z /\
  Nested n 1011471%Z /\
  Nested n 1917329%Z /\
  Nested n 2822991%Z /\
  Nested n 4633730%Z /\
  Nested n 5538808%Z /\
  Nested n 7348377%Z /\
  Nested n 8252870%Z.
Proof.
  destruct n as [|[|[|[|[|[|[|[|n]]]]]]]];try lia.
  - repeat apply conj.
    + exists 0%Z. split;vm_compute;congruence.
    + exists 0%Z. split;vm_compute;congruence.
    + exists 1%Z. split;vm_compute;congruence.
    + exists 1%Z. split;vm_compute;congruence.
    + exists 0%Z. split;vm_compute;congruence.
    + exists 0%Z. split;vm_compute;congruence.
    + exists 1%Z. split;vm_compute;congruence.
    + exists 1%Z. split;vm_compute;congruence.
    + exists 0%Z. split;vm_compute;congruence.
    + exists 0%Z. split;vm_compute;congruence.
    + exists 0%Z. split;vm_compute;congruence.
    + exists 0%Z. split;vm_compute;congruence.
    + exists 1%Z. split;vm_compute;congruence.
    + exists 1%Z. split;vm_compute;congruence.
    + exists 1%Z. split;vm_compute;congruence.
  - repeat apply conj.
    + exists 0%Z. split;vm_compute;congruence.
    + exists 4%Z. split;vm_compute;congruence.
    + exists 6%Z. split;vm_compute;congruence.
    + exists 9%Z. split;vm_compute;congruence.
    + exists 2%Z. split;vm_compute;congruence.
    + exists 4%Z. split;vm_compute;congruence.
    + exists 6%Z. split;vm_compute;congruence.
    + exists 8%Z. split;vm_compute;congruence.
    + exists 1%Z. split;vm_compute;congruence.
    + exists 2%Z. split;vm_compute;congruence.
    + exists 3%Z. split;vm_compute;congruence.
    + exists 5%Z. split;vm_compute;congruence.
    + exists 6%Z. split;vm_compute;congruence.
    + exists 7%Z. split;vm_compute;congruence.
    + exists 8%Z. split;vm_compute;congruence.
  - repeat apply conj.
    + exists 1%Z. split;vm_compute;congruence.
    + exists 37%Z. split;vm_compute;congruence.
    + exists 64%Z. split;vm_compute;congruence.
    + exists 92%Z. split;vm_compute;congruence.
    + exists 16%Z. split;vm_compute;congruence.
    + exists 38%Z. split;vm_compute;congruence.
    + exists 60%Z. split;vm_compute;congruence.
    + exists 82%Z. split;vm_compute;congruence.
    + exists 10%Z. split;vm_compute;congruence.
    + exists 19%Z. split;vm_compute;congruence.
    + exists 28%Z. split;vm_compute;congruence.
    + exists 46%Z. split;vm_compute;congruence.
    + exists 55%Z. split;vm_compute;congruence.
    + exists 73%Z. split;vm_compute;congruence.
    + exists 83%Z. split;vm_compute;congruence.
  - repeat apply conj.
    + exists 11%Z. split;vm_compute;congruence.
    + exists 373%Z. split;vm_compute;congruence.
    + exists 644%Z. split;vm_compute;congruence.
    + exists 916%Z. split;vm_compute;congruence.
    + exists 156%Z. split;vm_compute;congruence.
    + exists 378%Z. split;vm_compute;congruence.
    + exists 599%Z. split;vm_compute;congruence.
    + exists 820%Z. split;vm_compute;congruence.
    + exists 101%Z. split;vm_compute;congruence.
    + exists 192%Z. split;vm_compute;congruence.
    + exists 282%Z. split;vm_compute;congruence.
    + exists 463%Z. split;vm_compute;congruence.
    + exists 554%Z. split;vm_compute;congruence.
    + exists 735%Z. split;vm_compute;congruence.
    + exists 825%Z. split;vm_compute;congruence.
  - repeat apply conj.
    + exists 105%Z. split;vm_compute;congruence.
    + exists 3728%Z. split;vm_compute;congruence.
    + exists 6444%Z. split;vm_compute;congruence.
    + exists 9157%Z. split;vm_compute;congruence.
    + exists 1564%Z. split;vm_compute;congruence.
    + exists 3776%Z. split;vm_compute;congruence.
    + exists 5989%Z. split;vm_compute;congruence.
    + exists 8202%Z. split;vm_compute;congruence.
    + exists 1011%Z. split;vm_compute;congruence.
    + exists 1917%Z. split;vm_compute;congruence.
    + exists 2823%Z. split;vm_compute;congruence.
    + exists 4634%Z. split;vm_compute;congruence.
    + exists 5539%Z. split;vm_compute;congruence.
    + exists 7348%Z. split;vm_compute;congruence.
    + exists 8253%Z. split;vm_compute;congruence.
  - repeat apply conj.
    + exists 1054%Z. split;vm_compute;congruence.
    + exists 37285%Z. split;vm_compute;congruence.
    + exists 64437%Z. split;vm_compute;congruence.
    + exists 91572%Z. split;vm_compute;congruence.
    + exists 15635%Z. split;vm_compute;congruence.
    + exists 37764%Z. split;vm_compute;congruence.
    + exists 59892%Z. split;vm_compute;congruence.
    + exists 82018%Z. split;vm_compute;congruence.
    + exists 10115%Z. split;vm_compute;congruence.
    + exists 19173%Z. split;vm_compute;congruence.
    + exists 28230%Z. split;vm_compute;congruence.
    + exists 46337%Z. split;vm_compute;congruence.
    + exists 55388%Z. split;vm_compute;congruence.
    + exists 73484%Z. split;vm_compute;congruence.
    + exists 82529%Z. split;vm_compute;congruence.
  - repeat apply conj.
    + exists 10542%Z. split;vm_compute;congruence.
    + exists 372846%Z. split;vm_compute;congruence.
    + exists 644369%Z. split;vm_compute;congruence.
    + exists 915717%Z. split;vm_compute;congruence.
    + exists 156350%Z. split;vm_compute;congruence.
    + exists 377640%Z. split;vm_compute;congruence.
    + exists 598916%Z. split;vm_compute;congruence.
    + exists 820181%Z. split;vm_compute;congruence.
    + exists 101147%Z. split;vm_compute;congruence.
    + exists 191733%Z. split;vm_compute;congruence.
    + exists 282299%Z. split;vm_compute;congruence.
    + exists 463373%Z. split;vm_compute;congruence.
    + exists 553881%Z. split;vm_compute;congruence.
    + exists 734838%Z. split;vm_compute;congruence.
    + exists 825287%Z. split;vm_compute;congruence.
  - repeat apply conj.
    + exists 105419%Z. split;vm_compute;congruence.
    + exists 3728458%Z. split;vm_compute;congruence.
    + exists 6443690%Z. split;vm_compute;congruence.
    + exists 9157167%Z. split;vm_compute;congruence.
    + exists 1563504%Z. split;vm_compute;congruence.
    + exists 3776396%Z. split;vm_compute;congruence.
    + exists 5989164%Z. split;vm_compute;congruence.
    + exists 8201807%Z. split;vm_compute;congruence.
    + exists 1011471%Z. split;vm_compute;congruence.
    + exists 1917329%Z. split;vm_compute;congruence.
    + exists 2822991%Z. split;vm_compute;congruence.
    + exists 4633730%Z. split;vm_compute;congruence.
    + exists 5538808%Z. split;vm_compute;congruence.
    + exists 7348377%Z. split;vm_compute;congruence.
    + exists 8252870%Z. split;vm_compute;congruence.
Qed.

Theorem alternative_law (n:nat) (h:(n<8)%nat) : AllEvents n rivalX rivalY rivalD.
Proof.
  destruct brackets_law as [b0 [b1 [b2 [b3 [b4 [b5 [b6 [b7 [b8 [b9 [b10 [b11 [b12 [b13 b14]]]]]]]]]]]]]].
  destruct (aligned_law n h) as [i0 [i1 [i2 [i3 [i4 [i5 [i6 [i7 [i8 [i9 [i10 [i11 [i12 [i13 i14]]]]]]]]]]]]]].
  unfold AllEvents,Selected. repeat apply conj.
  - exact (lower_law n _ _ _ _ i0 b0).
  - exact (lower_law n _ _ _ _ i1 b1).
  - exact (lower_law n _ _ _ _ i2 b2).
  - exact (lower_law n _ _ _ _ i3 b3).
  - exact (lower_law n _ _ _ _ i4 b4).
  - exact (lower_law n _ _ _ _ i5 b5).
  - exact (lower_law n _ _ _ _ i6 b6).
  - exact (lower_law n _ _ _ _ i7 b7).
  - exact (lower_law n _ _ _ _ i8 b8).
  - exact (lower_law n _ _ _ _ i9 b9).
  - exact (lower_law n _ _ _ _ i10 b10).
  - exact (lower_law n _ _ _ _ i11 b11).
  - exact (lower_law n _ _ _ _ i12 b12).
  - exact (lower_law n _ _ _ _ i13 b13).
  - exact (lower_law n _ _ _ _ i14 b14).
Qed.

Theorem exists_law (n:nat) (p:Q) (w:K)
    (low:swing 10 p base w 0<0) (high:0<swing 10 p base w 1) :
    Agrees n p p base w.
Proof.
  destruct (TimeBoxes.visit_law p base w 0 1 (Rle_refl _) Rlt_0_1 (Rle_refl _) low high) as [a [hit _]].
  set (u:=10^n*a-1/2).
  destruct (archimed u) as [x y].
  assert (z:Seen (up u) (2*10^n*a)) by (unfold Seen,u in *;split;lra).
  exists a,a. split. exact hit. split. exact hit. exists (up u). tauto.
Qed.

Theorem complete_law (n:nat) : AllEvents n originX originY base.
Proof.
  unfold AllEvents,Selected. repeat apply conj.
  all: apply exists_law;unfold swing,originX,originY,base,ClockAlgebra.val;
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd];lra.
Qed.

Definition Ends (p q d:Q) :=
  swing 10 p d (-1) 0>0 /\ swing 10 p d 1 0<0 /\
  swing 10 q d 7 0>0 /\ swing 10 q d 9 0<0 /\
  swing 10 p d 21 1>0 /\ swing 10 p d 23 1<0 /\
  swing 10 q d 15 1>0 /\ swing 10 q d 17 1<0.

Theorem endpoints_law : Ends originX originY base /\ Ends rivalX rivalY rivalD.
Proof.
  unfold Ends,swing,originX,originY,base,rivalX,rivalY,rivalD,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra.
Qed.

Theorem reference_law : Hyper originX originY base.
Proof. exact (upper_law 8 (ltac:(lia)) _ _ _ parent_law (proj1 (complete_law 8))). Qed.

Definition Forces (n:nat) (record:nat->Q->Q->Q->Prop) :=
  forall p q d:Q, Allowed p q d -> record n p q d -> Hyper p q d.

Theorem exact_law (n:nat) (record:nat->Q->Q->Q->Prop)
    (keeps:forall p q d, record n p q d -> Selected n p q d)
    (within:forall p q d, AllEvents n p q d -> record n p q d) :
    Forces n record <-> (8<=n)%nat.
Proof.
  split.
  - intros s. destruct (Nat.le_gt_cases 8 n) as [h|g]. exact h.
    pose proof (proj2 (s _ _ _ rival_law (within _ _ _ (alternative_law n g)))) as k.
    pose proof (proj2 ellipse_law) as e. lra.
  - intros g p q d ok c. exact (upper_law n g p q d ok (keeps _ _ _ c)).
Qed.

Theorem minimal_law (n:nat) :
    (Forces n Selected <-> (8<=n)%nat) /\ (Forces n AllEvents <-> (8<=n)%nat).
Proof.
  split;apply exact_law;intros p q d h;[exact h|exact (proj1 h)|exact (proj1 h)|exact h].
Qed.
