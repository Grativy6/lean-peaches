(* Count cancellations at the moving centers independently from
   cancellations at the fixed evaluation point. Classical logic
   extracts eventual bounds from the no-smaller-polynomial result. *)
From Stdlib Require Import Arith Lia ZArith Classical_Prop.
Require Import NaturalOrder FirstSlope TwoPrices CrossSlope PolynomialRows
  SplitRows HighFactors SmallSlot.
Require RowScale.
Open Scope Z_scope.

Definition visible k f q :=
   forall n,(q<=n)%nat -> RowScale.hit n k -> ~(bits q|f (Z.of_nat n)).
Lemma threshold k f : ~valued k f -> exists q,visible k f q.
Proof.
  intro H. apply NNPP;intro N. apply H. intro r. apply NNPP;intro M.
  apply N. exists r. intros n L F V. apply M;exists n;auto.
Qed.
Lemma point k : (0<k)%nat -> exists t q,
    tangent (poly k) t /\ visible k t q /\ regular k q.
Proof.
  intro K. destruct (slope_limit _ K) as [t [T V]].
  destruct (threshold _ _ V) as [q H].
  exists t,q;split;[exact T|]. split;[exact H|exact (regular_of_visible _ _ _ K T H)].
Qed.

Definition trace k m (f g:curve) :=
  forall a,late k (fun z=>(bits (a*m)|f (z+bits a)+z*g (z+bits a))).
Definition local x m (f g:curve) y :=
  forall a,(bits (a*m)|f (x+bits a)+y*g (x+bits a)).

Lemma free_fixed x f : fixed x 0 f.
Proof.
  exists O. intros a H. replace (a*0-0)%nat with O by lia;apply Z.divide_1_l.
Qed.

Lemma not_zero k q x m d f t g u :
    (2<=k)%nat -> (d<k*m)%nat -> endless k -> regular k q -> poly k x<>0 ->
    within d f -> within d g -> tangent f t -> tangent g u ->
    ((exists n,f n<>0) \/ (exists n,g n<>0)) ->
    trace k m f g -> exists n,cross f t g u n <> 0.
Proof.
  intros K D E Q X F G T U A L. apply NNPP;intro N.
  assert (W:forall n,cross f t g u n=0) by
    (intro n;destruct (Z.eq_dec (cross f t g u n) 0);auto;exfalso;apply N;now exists n).
  destruct (classic (exists n,g n<>0)) as [H|H].
  - destruct (proportional d f t g u F G T U H W) as [a [b [B P]]].
    assert (J:degree 1 (fun z=>a+z*b)).
    { exists b;split;[assumption|]. apply (horner O b _ (fun _=>b) a);easy. }
    destruct (threshold _ _ (no_smaller k 1 ltac:(lia) _ J)) as [i I].
    assert (S0:stream k m g).
    { exists i;intros r R. destruct (L r) as [M V].
      exists (Nat.max i M);intros n A1 A2.
      destruct (le_dec (r*m) i) as [low|high].
      { replace (r*m-i)%nat with O by lia;apply Z.divide_1_l. }
      destruct (far _ _ (I n ltac:(lia) A2)) as [J1 J2].
      apply (strip _ _ _ (r*m)%nat J1);[lia|].
      set (z:=Z.of_nat n). fold z.
      replace ((a+z*b)*g (z+bits r)) with
        (b*(f (z+bits r)+z*g (z+bits r))) by (rewrite Z.mul_add_distr_l,P;ring).
      apply Z.divide_mul_r,V;auto;lia. }
    pose proof (total_degree k q x 0 m g d ltac:(lia) E Q X G H (free_fixed _ _) S0). lia.
  - assert (Z0:forall n,g n=0).
    { intro n;destruct (Z.eq_dec (g n) 0);auto;exfalso;apply H;now exists n. }
    assert (S0:stream k m f).
    { exists O. intros r R. destruct (L r) as [M V]. exists M;intros n A1 A2.
      specialize (V n A1 A2). rewrite Z0,Z.mul_0_r,Z.add_0_r in V.
      rewrite Nat.sub_0_r;exact V. }
    assert (Y:exists n,f n<>0) by tauto.
    pose proof (total_degree k q x 0 m f d ltac:(lia) E Q X F Y (free_fixed _ _) S0). lia.
Qed.

Lemma moving_cross k m f t g u : trace k (S m) f g -> trace k m t u ->
   stream k m (cross f t g u).
Proof.
  intros A B. exists O;intros a _.
  destruct (A a) as [l L]. destruct (B a) as [r R].
  exists (Nat.max l r);intros n N H.
  rewrite Nat.sub_0_r,(remove _ _ _ _ _ (Z.of_nat n)).
  apply Z.divide_sub_r;apply Z.divide_mul_l.
  - apply R;auto;lia.
  - eapply lower;[|apply L;auto;lia]. nia.
Qed.
Lemma at_cross x y s f t g u : local x (S s) f g y -> local x s t u y ->
   fixed x s (cross f t g u).
Proof.
  intros A B. exists O;intros a _. rewrite Nat.sub_0_r,(remove _ _ _ _ _ y).
  apply Z.divide_sub_r;apply Z.divide_mul_l.
  - apply B.
  - eapply lower;[|apply A]. nia.
Qed.

(* The contradiction only needs evaluation on ordinary integer shifts.
   No root, analytic extension or division by a formal series occurs here. *)
Theorem two_orders k q x y m s d f t g u :
   (2<=k)%nat -> (d<k*S m)%nat -> endless k -> regular k q -> poly k x<>0 ->
   within d f -> within d g -> tangent f t -> tangent g u ->
   ((exists n,f n<>0) \/ (exists n,g n<>0)) ->
   trace k (S m) f g -> trace k m t u ->
   local x (S s) f g y -> local x s t u y ->
   (k*m+s <= d+d)%nat.
Proof.
  intros K D E R X F G T U Z0 A B C W.
  pose proof (not_zero _ _ _ _ _ _ _ _ _ K D E R X F G T U Z0 A) as N.
  exact (total_degree k q x s m _ _ ltac:(lia) E R X
    (bill _ _ _ _ _ F G T U) N (at_cross _ _ _ _ _ _ _ C W) (moving_cross _ _ _ _ _ _ A B)).
Qed.
