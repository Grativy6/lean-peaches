From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots Secants Parabola.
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



Definition Times (m:nat) (x:nat->K) :=
  (forall i,(i<m)%nat -> 0<=x i /\ x i<=1) /\ (forall i j,(i<j)%nat -> (j<m)%nat -> x i<x j).

Definition Same (m:nat) (x:nat->K) (u p d:Q) :=
  forall i,(i<m)%nat -> ratio p d (x i)=ratio u base (x i).

Definition DeterminesShape (m n:nat) (x y:nat->K) :=
  forall p q d:Q, Allowed p q d -> Same m x originX p d -> Same n y originY q d -> Hyper p q d.

Theorem ordered_law (p:Q) (h:Rising p base) (a b:K) (x:0<=a) (y:a<b) (z:b<=1) :
    ratio p base a<ratio p base b.
Proof.
  unfold ratio.
  pose proof (base_law a x (ltac:(lra))) as ha.
  pose proof (base_law b (ltac:(lra)) z) as hb.
  apply (Rmult_lt_reg_r (val base a*val base b)). nra.
  replace (val p a/val base a*(val base a*val base b)) with (val p a*val base b) by (field;lra).
  replace (val p b/val base b*(val base a*val base b)) with (val p b*val base a) by (field;lra).
  pose proof (h _ _ x y z) as k. unfold stride in k. lra.
Qed.

Theorem two_law (m:nat) (x:nat->K) (h:Times m x) (low:(m<3)%nat)
    (p q:Q) (hp:Rising p base) (hq:Rising q base) :
    exists a b:K, 0<a /\ forall i,(i<m)%nat -> a*ratio q base (x i)+b=ratio p base (x i).
Proof.
  destruct (Nat.le_gt_cases 2 m) as [c|c].
  - destruct h as [inside ord].
    assert (g:forall u:Q,Rising u base->ratio u base (x 0%nat)<ratio u base (x 1%nat)).
    { intros u r. apply FewValues.ordered_law. exact r.
      exact (proj1 (inside 0%nat (ltac:(lia)))). apply ord;lia. exact (proj2 (inside 1%nat (ltac:(lia)))). }
    set (a:=(ratio p base (x 1%nat)-ratio p base (x 0%nat))/(ratio q base (x 1%nat)-ratio q base (x 0%nat))).
    pose proof (g q hq) as j. pose proof (g p hp) as t.
    assert (k:a*(ratio q base (x 1%nat)-ratio q base (x 0%nat))=ratio p base (x 1%nat)-ratio p base (x 0%nat))
      by (unfold a;field;lra).
    exists a,(ratio p base (x 0%nat)-a*ratio q base (x 0%nat)). split.
    + unfold a,Rdiv. apply Rmult_lt_0_compat. lra. apply Rinv_0_lt_compat. lra.
    + intros i z. destruct i as [|[|i]];[lra|lra|lia].
  - exists 1,(ratio p base (x 0%nat)-ratio q base (x 0%nat)). split. lra.
    intros i z. assert (i=0%nat) by lia. subst i. ring.
Qed.

Theorem straight_law (m:nat) (x:nat->K) (h:Times m x) (low:(m<3)%nat)
    (p q:Q) (hp:Rising p base) (hq:Rising q base) :
    exists a b:K, Rising (line q base a b) base /\ Same m x p (line q base a b) base.
Proof.
  destruct (two_law m x h low p q hp hq) as [a [b [z v]]].
  exists a,b. split.
  - intros s t l g r. unfold stride.
    rewrite (along_law R 0 1 Rplus Rmult Rminus Ropp RTheory). apply Rmult_lt_0_compat. exact z. exact (hq _ _ l g r).
  - intros i hi. destruct (proj1 h i hi) as [u w]. pose proof (base_law (x i) u w).
    rewrite <- (v i hi). unfold ratio.
    rewrite (affine_law R 0 1 Rplus Rmult Rminus Ropp RTheory). field;lra.
Qed.

Theorem sides_law (m n:nat) (x y:nat->K) (a:Times m x) (b:Times n y)
    (got:DeterminesShape m n x y) : (3<=m)%nat /\ (3<=n)%nat.
Proof.
  destruct parent_law as [leg [xr yr]]. split.
  - destruct (Nat.le_gt_cases 3 m) as [u|low]. exact u.
    destruct (straight_law _ _ a low _ _ xr yr) as [s [t [k h]]].
    pose proof (proj2 (got _ _ _ (conj leg (conj k yr)) h (fun i _=>eq_refl))) as z.
    rewrite outline_law,(row_law R 0 1 Rplus Rmult Rminus Ropp RTheory) in z. lra.
  - destruct (Nat.le_gt_cases 3 n) as [u|low]. exact u.
    destruct (straight_law _ _ b low _ _ yr xr) as [s [t [k h]]].
    pose proof (proj2 (got _ _ _ (conj leg (conj xr k)) (fun i _=>eq_refl) h)) as z.
    rewrite outline_law,(column_law R 0 1 Rplus Rmult Rminus Ropp RTheory) in z. lra.
Qed.

Theorem fits_law (x:nat->K) (a:Times 3 x) (p:Q) :
    Same 3 x p (fit p (x 0%nat) (x 1%nat) (x 2%nat)) flat.
Proof.
  destruct a as [bound ord].
  destruct (interpolate_law p (x 0%nat) (x 1%nat) (x 2%nat)
    (proj1 (bound 0%nat (ltac:(lia)))) (ord 0%nat 1%nat (ltac:(lia)) (ltac:(lia)))
    (ord 1%nat 2%nat (ltac:(lia)) (ltac:(lia))) (proj2 (bound 2%nat (ltac:(lia))))) as [l [k h]].
  intros i hi. destruct i as [|[|[|i]]];[exact l|exact k|exact h|lia].
Qed.

Theorem balanced_law (x y:nat->K) (a:Times 3 x) (b:Times 3 y) :
    exists p q:Q, Allowed p q flat /\ Drawn p q flat /\ outline p q flat=0 /\
      Same 3 x originX p flat /\ Same 3 y originY q flat.
Proof.
  assert (g:forall s:nat->K, Times 3 s ->
    (SmallTurn (fit originX (s 0%nat) (s 1%nat) (s 2%nat)) /\ 1/1000<qc (fit originX (s 0%nat) (s 1%nat) (s 2%nat))) /\
    (SmallTurn (fit originY (s 0%nat) (s 1%nat) (s 2%nat)) /\ qc (fit originY (s 0%nat) (s 1%nat) (s 2%nat))<1/10000)).
  { intros s [bound ord]. apply small_law.
    exact (proj1 (bound 0%nat (ltac:(lia)))). apply ord;lia. apply ord;lia. exact (proj2 (bound 2%nat (ltac:(lia)))). }
  destruct (parabola_law _ _ (proj1 (g x a)) (proj2 (g y b))) as [u [v w]].
  eexists. eexists. exact (conj u (conj v (conj w (conj (fits_law _ a _) (fits_law _ b _))))).
Qed.

Theorem necessary_law (m n:nat) (x y:nat->K) (a:Times m x) (b:Times n y)
    (got:DeterminesShape m n x y) : (7<=m+n)%nat.
Proof.
  destruct (FewValues.sides_law m n x y a b got) as [left right].
  destruct (Nat.le_gt_cases 7 (m+n)) as [z|low]. exact z.
  assert (m=3%nat) by lia. assert (n=3%nat) by lia. subst m n.
  destruct (balanced_law x y a b) as [p [q [u [_ [w [f g]]]]]].
  pose proof (proj2 (got p q _ u f g)). lra.
Qed.
