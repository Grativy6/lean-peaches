From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues.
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



Definition XWall (w:K) := w=1 \/ w=3 \/ w=5 \/ w=7 \/ w=9 \/ w=11 \/ w=13 \/ w=15 \/ w=17 \/ w=19 \/ w=21.
Definition YWall (w:K) := w=9 \/ w=11 \/ w=13 \/ w=15.

Definition Retain (n m:nat) (x:nat->K) (u p d:Q) :=
  forall i,(i<m)%nat -> Agrees n u p d (wave 10 u base (x i)).
Definition Menu (m r:nat) (x y:nat->K) :=
  Times m x /\ Times r y /\ (forall i,(i<m)%nat -> XWall (wave 10 originX base (x i))) /\
  (forall i,(i<r)%nat -> YWall (wave 10 originY base (y i))).
Definition Wins (n m r:nat) (x y:nat->K) :=
  forall p q d:Q,Allowed p q d -> Retain n m x originX p d -> Retain n r y originY q d -> Hyper p q d.
Definition Possible (n limit:nat) :=
  exists (m r:nat) (x y:nat->K), (m+r<=limit)%nat /\ Menu m r x y /\ Wins n m r x y.

Theorem from_all_law (n m r:nat) (x y:nat->K) (menu:Menu m r x y)
    (p q d:Q) (all:AllEvents n p q d) : Retain n m x originX p d /\ Retain n r y originY q d.
Proof.
  destruct menu as [_ [_ [xw yw]]].
  destruct all as [[a [b [c [e [f [g [h j]]]]]]] [i [k [l [s [t [u v]]]]]]].
  split.
  - intros z hz.
    destruct (xw z hz) as [o|[o|[o|[o|[o|[o|[o|[o|[o|[o|o]]]]]]]]]];rewrite o;assumption.
  - intros z hz. destruct (yw z hz) as [o|[o|[o|o]]];rewrite o;assumption.
Qed.

Theorem exact_law (n m:nat) (x:nat->K) (u p d:Q) (leg:Legal d)
    (h:Times m x) (f:Same m x u p d) : Retain n m x u p d.
Proof.
  intros i hi. set (t:=x i). set (v:=10^n*t-1/2).
  destruct (proj1 h i hi) as [lo bound].
  destruct (archimed v) as [a b].
  assert (s:Seen (up v) (2*10^n*t)) by (unfold Seen,v in *;split;lra).
  exists t,t. split.
  - split. exact lo. split. exact bound.
    apply (proj2 (proj2 (proj2 (sign_law 10 u base _ _ base_law lo bound)))). reflexivity.
  - split.
    + split. exact lo. split. exact bound.
      apply (proj2 (proj2 (proj2 (sign_law 10 p d _ _ leg lo bound)))).
      unfold wave. rewrite (f i hi). reflexivity.
    + exists (up v). exact (conj s s).
Qed.

Theorem cost_law (n limit:nat) (ok:Possible n limit) : (8<=n)%nat /\ (7<=limit)%nat.
Proof.
  destruct ok as [m [r [x [y [num [menu earn]]]]]].
  assert (a:Forces n AllEvents).
  { intros p q d leg h. destruct (from_all_law n m r x y menu p q d h) as [i j]. exact (earn _ _ _ leg i j). }
  assert (b:DeterminesShape m r x y).
  { intros p q d allow left right.
    exact (earn _ _ _ allow (PickEvents.exact_law n _ _ _ _ _ (proj1 allow) (proj1 menu) left)
      (PickEvents.exact_law n _ _ _ _ _ (proj1 allow) (proj1 (proj2 menu)) right)). }
  split. exact (proj1 (proj2 (minimal_law n)) a).
  pose proof (necessary_law _ _ _ _ (proj1 menu) (proj1 (proj2 menu)) b). lia.
Qed.

Theorem instant_law (n:nat) (u p d:Q) (w:K) (z:Agrees n u p d w) :
    exists a:K,0<=a /\ a<=1 /\ wave 10 u base a=w.
Proof.
  destruct z as [a [b [[lo [hi eq]] _]]].
  exists a. exact (conj lo (conj hi (proj1 (proj2 (proj2 (sign_law _ _ _ _ _ base_law lo hi))) eq))).
Qed.

Theorem order_law (p:Q) (h:Rising p base) (a b:K) (lo:0<=b) (hi:a<=1)
    (f:wave 10 p base a<wave 10 p base b) : a<b.
Proof.
  destruct (Rtotal_order a b) as [k|[k|k]]. exact k. subst b. lra.
  pose proof (FewValues.ordered_law p h b a lo k hi). unfold wave in f. lra.
Qed.
