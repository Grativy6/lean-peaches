From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings OneDigit Spare Outside.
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



Definition Times (m:nat) (x:nat->K) :=
  (forall i, (i<m)%nat -> 0<=x i /\ x i<=1) /\ (forall i j, (i<j)%nat -> (j<m)%nat -> x i<x j).

Definition Determines (m n:nat) (x y:nat->K) :=
  forall p q d:Q, Legal d ->
    (forall i,(i<m)%nat -> ratio p d (x i)=ratio numX base (x i)) ->
    (forall i,(i<n)%nat -> ratio q d (y i)=ratio numY base (y i)) ->
    forall t:K,0<=t -> t<=1 -> ratio p d t=ratio numX base t /\ ratio q d t=ratio numY base t.

Theorem equality_law (p u d:Q) (h:Legal d) (t:K) (lo:0<=t) (hi:t<=1) :
    ratio p d t=ratio u base t <-> cross p u d t=0.
Proof.
  unfold ratio,cross.
  pose proof (h t lo hi). pose proof (base_law t lo hi).
  split;intros e.
  - apply Rmult_eq_compat_r with (r:=val d t*val base t) in e. field_simplify in e;lra.
  - apply Rmult_eq_reg_r with (r:=val d t*val base t);[|nra].
    replace (val p t / val d t * (val d t * val base t)) with (val p t*val base t) by (field;lra).
    replace (val u t / val base t * (val d t * val base t)) with (val u t*val d t) by (field;lra). lra.
Qed.

Theorem identity_law (p q d:Q) (h:Legal d)
    (same:forall t:K,0<=t -> t<=1 -> ratio p d t=ratio numX base t /\ ratio q d t=ratio numY base t) :
    Identical p q d.
Proof.
  assert (x:forall s:K,0<=s -> s<=1 -> cross p numX d s=0)
    by (intros s l u;apply (proj1 (equality_law p numX d h _ l u));apply (proj1 (same _ l u))).
  assert (y:forall s:K,0<=s -> s<=1 -> cross q numY d s=0)
    by (intros s l u;apply (proj1 (equality_law q numY d h _ l u));apply (proj2 (same _ l u))).
  apply eight_law.
  - exists 0,(1/4),(1/2),(3/4),1. repeat split;first [apply x;lra|lra].
  - apply triple_law. exists 0,(1/2),1. repeat split;first [apply y;lra|lra].
Qed.

Theorem translation_law (m n:nat) (x y:nat->K) (hx:Times m x) (hy:Times n y) :
    Determines m n x y <-> Gets m n x y.
Proof.
  split.
  - intros given p q d h gx gy. apply identity_law. exact h. apply given. exact h.
    + intros i hi. destruct (proj1 hx i hi) as [a b]. apply (proj2 (equality_law _ _ _ h _ a b)),gx,hi.
    + intros i hi. destruct (proj1 hy i hi) as [a b]. apply (proj2 (equality_law _ _ _ h _ a b)),gy,hi.
  - intros got p q d h gx gy. apply motion_law. exact h. apply got. exact h.
    + intros i hi. destruct (proj1 hx i hi) as [a b]. apply (proj1 (equality_law _ _ _ h _ a b)),gx,hi.
    + intros i hi. destruct (proj1 hy i hi) as [a b]. apply (proj1 (equality_law _ _ _ h _ a b)),gy,hi.
Qed.

Theorem three_law (m:nat) (x:nat->K) (f:K->K) (h:Times m x)
    (z:forall i,(i<m)%nat -> f (x i)=0) (k:(3<=m)%nat) : Triple f.
Proof.
  destruct h as [b r]. exists (x 0%nat),(x 1%nat),(x 2%nat).
  repeat split;first [apply r;lia|apply z;lia|apply (proj1 (b 0%nat (ltac:(lia))))|apply (proj2 (b 2%nat (ltac:(lia))))].
Qed.

Theorem four_law (m:nat) (x:nat->K) (f:K->K) (h:Times m x)
    (z:forall i,(i<m)%nat -> f (x i)=0) (k:(4<=m)%nat) : Four f.
Proof.
  destruct h as [b r]. exists (x 0%nat),(x 1%nat),(x 2%nat),(x 3%nat).
  repeat split;first [apply r;lia|apply z;lia|apply (proj1 (b 0%nat (ltac:(lia))))|apply (proj2 (b 3%nat (ltac:(lia))))].
Qed.

Theorem five_law (m:nat) (x:nat->K) (f:K->K) (h:Times m x)
    (z:forall i,(i<m)%nat -> f (x i)=0) (k:(5<=m)%nat) : Five f.
Proof.
  destruct h as [b r]. exists (x 0%nat),(x 1%nat),(x 2%nat),(x 3%nat),(x 4%nat).
  repeat split;first [apply r;lia|apply z;lia|apply (proj1 (b 0%nat (ltac:(lia))))|apply (proj2 (b 4%nat (ltac:(lia))))].
Qed.

Theorem exact_law (m n:nat) (x y:nat->K) (a:Times m x) (b:Times n y) :
    Determines m n x y <-> (3<=m)%nat /\ (3<=n)%nat /\ (8<=m+n)%nat.
Proof.
  rewrite (translation_law _ _ _ _ a b). split.
  - intros got. pose proof (sides_law m n x y got). pose proof (total_law m n x y got). tauto.
  - intros [hm [hn u]] p q d h hx hy.
    pose proof (three_law _ _ _ a hx hm) as t.
    pose proof (three_law _ _ _ b hy hn) as w.
    destruct (Nat.le_gt_cases 5 m) as [g|g].
    + exact (eight_law _ _ _ (five_law _ _ _ a hx g) (triple_law _ w)).
    + destruct (Nat.le_gt_cases 5 n) as [k|k].
      * exact (other_law p q d t w (vanishing_law _ _ _ (five_law _ _ _ b hy k))).
      * exact (wall_law p q d t w (four_law _ _ _ a hx (ltac:(lia))) (four_law _ _ _ b hy (ltac:(lia)))).
Qed.
