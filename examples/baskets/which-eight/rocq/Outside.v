From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings OneDigit FourRoots.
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

Local Abbreviation quartet := (FourRoots.quartet R Rmult Rminus).
Local Abbreviation tailPart := (FourRoots.tailPart R Rplus Rmult Rminus).



Definition Four (f:K->K) :=
  exists a b c d:K,0<=a /\ a<b /\ b<c /\ c<d /\ d<=1 /\ f a=0 /\ f b=0 /\ f c=0 /\ f d=0.

Theorem ends_law :
    exists l r:K,l<0 /\ 1<r /\ val base l=0 /\ val base r=0 /\
       0<val numX l /\ 0<val numX r /\ val numY l<0 /\ 0<val numY r.
Proof.
  assert (cont:continuity (val base)) by (intro t;unfold ClockAlgebra.val;reg).
  assert (low:val base (-1550)<0 /\ 0<val base (-1500)).
  { unfold ClockAlgebra.val,base. cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. split;lra. }
  assert (high:val base 890<0 /\ 0<val base 880).
  { unfold ClockAlgebra.val,base. cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. split;lra. }
  destruct (IVT _ (-1550) (-1500) cont (ltac:(lra)) (proj1 low) (proj2 low)) as [l [[a b] p]].
  destruct (IVT_cor _ 880 890 cont (ltac:(lra)) (ltac:(destruct high;nra))) as [r [[c d] q]].
  exists l,r. split. lra. split. lra. split. exact p. split. exact q.
  unfold ClockAlgebra.val,numX,numY.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  pose proof (Rle_0_sqr (l+1500)). unfold Rsqr in *.
  repeat split;nra.
Qed.

Theorem vanishing_law (p u d:Q) (z:Five (cross p u d)) : forall t,cross p u d t=0.
Proof.
  unfold Five,cross in z. setoid_rewrite (products_law R 0 1 Rplus Rmult Rminus Ropp RTheory) in z.
  destruct (quartic_law (m0 p base-m0 u d) (m1 p base-m1 u d) (m2 p base-m2 u d)
    (m3 p base-m3 u d) (m4 p base-m4 u d) z) as [a [b [c [e f]]]].
  intro t. unfold cross. rewrite (products_law R 0 1 Rplus Rmult Rminus Ropp RTheory),a,b,c,e,f.
  unfold ClockAlgebra.p4,ClockAlgebra.p3,ClockAlgebra.p2,ClockAlgebra.p1. ring.
Qed.

Theorem factor_law (a b c d e:K) (z:Four (p4 a b c d e)) (l r:K) (lo:l<0) (hi:1<r) :
    (forall t,p4 a b c d e t=0) \/ 0<p4 a b c d e l*p4 a b c d e r.
Proof.
  destruct z as [x [y [u [v [f [g [h [i [j [k1 [k2 [k3 k4]]]]]]]]]]]].
  pose proof (reduction_law R 0 1 Rplus Rmult Rminus Ropp RTheory a b c d e x y u v) as split0.
  assert (zero:forall t:K,p4 a b c d e t=0 -> quartet x y u v t=0 -> tailPart a b c d e x y u v t=0).
  { intros t ev cut. pose proof (split0 t) as z. rewrite cut in z. lra. }
  pose proof (zero x k1 (ltac:(unfold FourRoots.quartet;ring))) as a1.
  pose proof (zero y k2 (ltac:(unfold FourRoots.quartet;ring))) as a2.
  pose proof (zero u k3 (ltac:(unfold FourRoots.quartet;ring))) as a3.
  pose proof (zero v k4 (ltac:(unfold FourRoots.quartet;ring))) as a4.
  unfold FourRoots.tailPart in a1,a2,a3,a4.
  destruct (cubic_law _ _ _ _ _ _ _ _ g h i a1 a2 a3 a4) as [u1 [u2 [u3 u4]]].
  assert (formula:forall t:K,p4 a b c d e t=e*quartet x y u v t).
  { intro t. rewrite (split0 t). unfold FourRoots.tailPart. rewrite u1,u2,u3,u4.
    unfold ClockAlgebra.p3,ClockAlgebra.p2,ClockAlgebra.p1. ring. }
  destruct (Req_dec e 0) as [m|m].
  - left. intro t. rewrite formula,m. ring.
  - right. assert (q:0<quartet x y u v l).
    { rewrite (reverse_law R 0 1 Rplus Rmult Rminus Ropp RTheory).
      repeat apply Rmult_lt_0_compat;lra. }
    assert (t:0<quartet x y u v r) by (unfold FourRoots.quartet;repeat apply Rmult_lt_0_compat;lra).
    rewrite !formula.
    replace (e*quartet x y u v l*(e*quartet x y u v r)) with (e^2*quartet x y u v l*quartet x y u v r) by ring.
    apply Rmult_lt_0_compat. apply Rmult_lt_0_compat. nra. exact q. exact t.
Qed.

Theorem dichotomy_law (p u d:Q) (h:Four (cross p u d))
    (l r:K) (lo:l<0) (hi:1<r) :
    (forall t,cross p u d t=0) \/ 0<cross p u d l*cross p u d r.
Proof.
  unfold cross,Four in *. setoid_rewrite (products_law R 0 1 Rplus Rmult Rminus Ropp RTheory) in h.
  setoid_rewrite (products_law R 0 1 Rplus Rmult Rminus Ropp RTheory).
  exact (factor_law _ _ _ _ _ h l r lo hi).
Qed.

Theorem sign_law (p q d:Q) (fx:Four (cross p numX d)) (fy:Four (cross q numY d)) :
    (forall t,cross p numX d t=0) \/ (forall t,cross q numY d t=0).
Proof.
  destruct ends_law as [l [r [lo [hi [f [g [i [j [k s]]]]]]]]].
  destruct (dichotomy_law _ _ _ fx l r lo hi) as [a|a]. left. exact a.
  destruct (dichotomy_law _ _ _ fy l r lo hi) as [b|b]. right. exact b.
  assert (link:forall t:K,val base t=0 -> cross p numX d t*val numY t=cross q numY d t*val numX t).
  { intros t z. unfold cross. rewrite z. ring. }
  assert (u:cross p numX d l*cross p numX d r*(val numY l*val numY r) =
            cross q numY d l*cross q numY d r*(val numX l*val numX r)).
  { replace (cross p numX d l*cross p numX d r*(val numY l*val numY r)) with
      ((cross p numX d l*val numY l)*(cross p numX d r*val numY r)) by ring.
    rewrite (link l f),(link r g). ring. }
  assert (v:0<cross p numX d l*cross p numX d r*(-val numY l*val numY r))
    by (apply Rmult_lt_0_compat;[exact a|apply Rmult_lt_0_compat;lra]).
  assert (w:0<cross q numY d l*cross q numY d r*(val numX l*val numX r))
    by (apply Rmult_lt_0_compat;[exact b|apply Rmult_lt_0_compat;lra]).
  exfalso;lra.
Qed.

Definition Triple (f:K->K) := exists a b c:K,0<=a /\ a<b /\ b<c /\ c<=1 /\ f a=0 /\ f b=0 /\ f c=0.

Theorem triple_law (f:K->K) (t:Triple f) : ThreeOn f.
Proof.
  destruct t as [a [b [c [p [q [r [s [u [v w]]]]]]]]].
  exists a,b,c. split. exact q. split. exact r. repeat split;try assumption.
  all: pose proof (base_law a p (ltac:(lra)));pose proof (base_law b (ltac:(lra)) (ltac:(lra)));
    pose proof (base_law c (ltac:(lra)) s);lra.
Qed.

Theorem other_law (p q d:Q) (tx:Triple (cross p numX d)) (ty:Triple (cross q numY d))
    (y:forall t,cross q numY d t=0) : Identical p q d.
Proof.
  destruct ends_law as [l [r [lo [hi [f [g [_ [_ [i j]]]]]]]]].
  assert (left:forall t:K,val base t=0 -> val numY t<>0 -> cross p numX d t=0).
  { intros t h ne. pose proof (y t) as yz. unfold cross in yz |- *.
    rewrite h in yz. assert (val d t=0) by (assert (val numY t*val d t=0) by lra;destruct (Rmult_integral _ _ H);tauto).
    rewrite h,H. ring. }
  destruct tx as [a [b [c [u [v [w [z [a1 [a2 a3]]]]]]]]].
  apply eight_law. exists l,a,b,c,r.
  repeat split;try lra. apply left. exact f. lra. apply left. exact g. lra.
  exact (triple_law _ ty).
Qed.

Theorem wall_law (p q d:Q) (tx:Triple (cross p numX d)) (ty:Triple (cross q numY d))
    (fx:Four (cross p numX d)) (fy:Four (cross q numY d)) : Identical p q d.
Proof.
  destruct (sign_law _ _ _ fx fy) as [x|y].
  - apply eight_law. exists 0,1,2,3,4. repeat split;try lra;apply x. exact (triple_law _ ty).
  - exact (other_law p q d tx ty y).
Qed.
